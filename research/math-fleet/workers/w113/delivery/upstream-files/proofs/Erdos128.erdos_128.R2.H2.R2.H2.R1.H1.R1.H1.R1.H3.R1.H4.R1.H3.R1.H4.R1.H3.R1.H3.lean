import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
def t2787 := AffineClosure.negative t2383 l2383
def l2787 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2788 := AffineClosure.positive t2787 l2787
def l2788 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t3208 := AffineClosure.negative t2788 l2788
def l3208 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3209 := AffineClosure.positive t3208 l3208
def l3209 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3210 := AffineClosure.positive t3209 l3209
def l3210 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t3211 := AffineClosure.positive t3210 l3210
def t3212 := AffineClosure.negative t3210 l3210
def t3213 := AffineClosure.negative t3209 l3209
def l3213 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t3214 := AffineClosure.positive t3213 l3213
def l3214 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3215 := AffineClosure.positive t3214 l3214
def l3215 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3216 := AffineClosure.positive t3215 l3215
def t3217 := AffineClosure.negative t3215 l3215
def t3218 := AffineClosure.negative t3214 l3214
def l3218 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3219 := AffineClosure.positive t3218 l3218
def l3219 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3220 := AffineClosure.positive t3219 l3219
def t3221 := AffineClosure.negative t3219 l3219
def l3221 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3222 := AffineClosure.positive t3221 l3221
def l3222 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3223 := AffineClosure.positive t3222 l3222
def t3224 := AffineClosure.negative t3222 l3222
def t3225 := AffineClosure.negative t3221 l3221
def t3226 := AffineClosure.negative t3218 l3218
def t3227 := AffineClosure.negative t3213 l3213
def l3227 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,-1]
def t3228 := AffineClosure.positive t3227 l3227
def l3228 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3229 := AffineClosure.positive t3228 l3228
def l3229 : Linear 13 := ![-1,1,1,-1,1,-1,-1,-1,1,-1,1,1,-1]
def t3230 := AffineClosure.positive t3229 l3229
def l3230 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3231 := AffineClosure.positive t3230 l3230
def l3231 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3232 := AffineClosure.positive t3231 l3231
def t3233 := AffineClosure.negative t3231 l3231
def t3234 := AffineClosure.negative t3230 l3230
def l3234 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3235 := AffineClosure.positive t3234 l3234
def t3236 := AffineClosure.negative t3234 l3234
def l3236 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t3237 := AffineClosure.positive t3236 l3236
def t3238 := AffineClosure.negative t3236 l3236
def t3239 := AffineClosure.negative t3229 l3229
def l3239 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3240 := AffineClosure.positive t3239 l3239
def l3240 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t3241 := AffineClosure.positive t3240 l3240
def l3241 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3242 := AffineClosure.positive t3241 l3241
def t3243 := AffineClosure.negative t3241 l3241
def t3244 := AffineClosure.negative t3240 l3240
def l3244 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3245 := AffineClosure.positive t3244 l3244
def t3246 := AffineClosure.negative t3244 l3244
def t3247 := AffineClosure.negative t3239 l3239
def l3247 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t3248 := AffineClosure.positive t3247 l3247
def l3248 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3249 := AffineClosure.positive t3248 l3248
def t3250 := AffineClosure.negative t3248 l3248
def t3251 := AffineClosure.negative t3247 l3247
def l3251 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t3252 := AffineClosure.positive t3251 l3251
def t3253 := AffineClosure.negative t3251 l3251
def t3254 := AffineClosure.negative t3228 l3228
def t3255 := AffineClosure.negative t3227 l3227
def l3255 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3256 := AffineClosure.positive t3255 l3255
def l3256 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3257 := AffineClosure.positive t3256 l3256
def t3258 := AffineClosure.negative t3256 l3256
def l3258 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3259 := AffineClosure.positive t3258 l3258
def l3259 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3260 := AffineClosure.positive t3259 l3259
def t3261 := AffineClosure.negative t3259 l3259
def l3261 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3262 := AffineClosure.positive t3261 l3261
def t3263 := AffineClosure.negative t3261 l3261
def t3264 := AffineClosure.negative t3258 l3258
def t3265 := AffineClosure.negative t3255 l3255
def l3265 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3266 := AffineClosure.positive t3265 l3265
def t3267 := AffineClosure.negative t3265 l3265
def l3267 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3268 := AffineClosure.positive t3267 l3267
def l3268 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3269 := AffineClosure.positive t3268 l3268
def t3270 := AffineClosure.negative t3268 l3268
def t3271 := AffineClosure.negative t3267 l3267
def t3272 := AffineClosure.negative t3208 l3208
def l3272 : Linear 13 := ![1,-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3273 := AffineClosure.positive t3272 l3272
def l3273 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,-1,1,-1,-1,1]
def t3274 := AffineClosure.positive t3273 l3273
def l3274 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3275 := AffineClosure.positive t3274 l3274
def t3276 := AffineClosure.negative t3274 l3274
def l3276 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t3277 := AffineClosure.positive t3276 l3276
def l3277 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3278 := AffineClosure.positive t3277 l3277
def t3279 := AffineClosure.negative t3277 l3277
def l3279 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3280 := AffineClosure.positive t3279 l3279
def t3281 := AffineClosure.negative t3279 l3279
def t3282 := AffineClosure.negative t3276 l3276
def l3282 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3283 := AffineClosure.positive t3282 l3282
def t3284 := AffineClosure.negative t3282 l3282
def t3285 := AffineClosure.negative t3273 l3273
def l3285 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3286 := AffineClosure.positive t3285 l3285
def t3287 := AffineClosure.negative t3285 l3285
def t3288 := AffineClosure.negative t3272 l3272
def l3288 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3289 := AffineClosure.positive t3288 l3288
def l3289 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3290 := AffineClosure.positive t3289 l3289
def t3291 := AffineClosure.negative t3289 l3289
def t3292 := AffineClosure.negative t3288 l3288
end W113Vega13.C08

namespace W113Vega13.C08.N3211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,39944,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013502]⟩,⟨2,29386,0x121101010001,[.raw 2 0x375ddfd 23 0x323219311930022b022a141d0a1c0a180a116413012d02]⟩,⟨2,90987,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,58040,0x1121101010001,[.raw 2 0x175ddfd 23 0x7d327d31032b022a01261925141314120a117d13013502]⟩,⟨2,0x2a357,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,23496,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,2941,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x2c460,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,46288,0x10010201110,[.raw 2 0x3df7f57 19 0x13502032b022a01261925141314120a117d0f]⟩,⟨2,64879,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,93816,0x111021000011,[.raw 2 0x357dff5 23 0x12f021434142d012b2824101802170612021102102d13]⟩,⟨2,9050,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1434142d012b2824101802170612021102102d13012f02]⟩,⟨2,0x278b6,0x1001120111001,[.raw 2 0x1f5f57d 29 0xf330f30052f012b1e241e22081802170814081202101e032819013402]⟩,⟨2,24968,0x110101021100,[.raw 2 0x35ddf5f 10 0x1320202040133022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3211.length) := [(943,0,0),(2767,0,1),(3193,0,2),(1967,0,3),(3648,0,4),(1981,0,5),(1017,0,6),(1762,0,7),(2318,0,8),(1163,0,9),(835,0,10),(825,0,11),(2250,0,12),(935,1,1),(1661,1,2),(2097,1,3),(2037,1,4),(2036,1,5),(2228,1,6),(2229,1,7),(1650,1,8),(2074,1,9),(2487,1,10),(2357,1,11),(1687,1,12),(0x1abbd,1,25),(0x10e7ca,1,35),(0x4b2e06,1,36),(0x186529,1,46),(663,2,2),(1894,2,3),(1865,2,4),(1987,2,5),(2473,2,6),(2165,2,7),(1364,2,8),(2267,2,9),(2672,2,10),(2667,2,11),(1393,2,12),(1059,3,3),(1473,3,4),(2260,3,5),(2492,3,6),(2411,3,7),(1970,3,8),(2343,3,9),(2478,3,10),(2533,3,11),(2069,3,12),(0x2a5627,3,34),(1040,4,4),(1671,4,5),(2100,4,6),(1611,4,7),(895,4,8),(2272,4,9),(2067,4,10),(2254,4,11),(1237,4,12),(1088,5,5),(2261,5,6),(2249,5,7),(2231,5,8),(2320,5,9),(2441,5,10),(2245,5,11),(2256,5,12),(1022,6,6),(2142,6,7),(3067,6,8),(2242,6,9),(2000,6,10),(1846,6,11),(2896,6,12),(1215,7,7),(2155,7,8),(2113,7,9),(2469,7,10),(2179,7,11),(2231,7,12),(903,8,8),(2953,8,9),(2822,8,10),(3260,8,11),(1816,8,12),(1103,9,9),(1780,9,10),(2135,9,11),(2663,9,12),(960,10,10),(1947,10,11),(2676,10,12),(758,11,11),(3018,11,12),(93352,11,17),(0x83691,11,25),(812,12,12),(48033,12,24),(0x10e2a6,12,31),(94417,12,43),(33276,13,43),(36414,14,52),(3805,15,43),(35411,16,52),(0x194e3,17,24),(0x28ea2,17,29),(0x30443,17,48),(0x332fd,17,49),(0x1ac66,17,51),(16378,18,43),(0xc6dcf,18,51),(0x52c3d,18,52),(8949,19,29),(0x381da,19,44),(0x1cfef,19,48),(78009,19,50),(85216,19,52),(0x5ae7b,22,52),(39299,24,25),(0xec725,24,36),(5662,24,43),(0x19e19,24,45),(0x2ed4a,24,46),(219,24,51),(46036,25,29),(11583,25,31),(0x18bab,25,47),(0x4c197,25,49),(25266,27,43),(77691,27,46),(0x2b7e2,29,36),(7590,29,43),(0x31bb9,29,52),(0x226a9,29,53),(0x99510,31,34),(18330,31,46),(0xceb15,31,50),(0x466df,31,51),(0xbc4a0,31,52),(6525,33,43),(78307,33,52),(0x68487d,34,36),(8256,36,43),(0xc3666,36,44),(0x39c19,36,47),(0x145e78,36,49),(0x1920ff,36,50),(48235,36,51),(0x2ee96,36,52),(0xbb443,36,53),(697,40,43),(21979,42,50),(24039,42,51),(47166,42,52),(1566,43,43),(26453,43,49),(15108,43,50),(0xb9618,46,49),(77913,48,53),(0xdf3d7,49,49),(0xe2c31,49,52),(0x18f3a2,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13991,![3,0,-1,2,-2,1,0,1,-3,-1,-1,4,2]),(430,![29,7,6,16,-28,-18,-25,3,-13,9,40,-31,6]),(2592,![22,6,19,-7,-10,-3,-7,-10,-7,-3,-5,23,40]),(967,![36,-16,-32,-11,-39,-1,29,1,-37,21,28,40,-32]),(138,![19,31,21,18,-25,-4,-39,32,-40,-29,34,-35,-12])]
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
theorem conclusion : AffineWireTree.Solves t3211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3211

namespace W113Vega13.C08.N3212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x285b0,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x22676,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x33a41,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,10368,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x329a4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,10151,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,59930,0x110101021100,[.raw 2 0x35ddf5f 10 0x1320202040133022204]⟩,⟨2,5222,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,13905,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,20052,0x110101021010,[.raw 2 0x35ddf77 23 0x1320201040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,16144,0x111021000011,[.raw 2 0x357dff5 23 0x12f021434142d012b2824101802170612021102102d13]⟩,⟨2,5008,0x1001120111001,[.raw 2 0x1f5f57d 29 0xf330f30052f012b1e241e22081802170814081202101e032819013402]⟩,⟨2,0x20c49,0x1201100111001,[.raw 2 0x1f5f57d 10 0x1350222020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3212.length) := [(10949,0,0),(20921,0,1),(20559,0,2),(20441,0,3),(22766,0,4),(20608,0,5),(20205,0,6),(20100,0,7),(20757,0,8),(19884,0,9),(19970,0,10),(20275,0,11),(20350,0,12),(9777,1,1),(20105,1,2),(21375,1,3),(19462,1,4),(21056,1,5),(0x4c8ad,1,6),(21515,1,7),(20064,1,8),(21745,1,9),(21583,1,10),(20937,1,11),(20044,1,12),(0x3928d,1,17),(0x98614,1,18),(0x106692,1,35),(0x643fd5,1,36),(10160,2,2),(21262,2,3),(19981,2,4),(21193,2,5),(21216,2,6),(21308,2,7),(20383,2,8),(21343,2,9),(21261,2,10),(20881,2,11),(20151,2,12),(10299,3,3),(20715,3,4),(20672,3,5),(20680,3,6),(20706,3,7),(21144,3,8),(20675,3,9),(20714,3,10),(20914,3,11),(21397,3,12),(0x3d295,3,26),(0x761fb,3,34),(0xc725d,3,53),(10918,4,4),(20340,4,5),(20607,4,6),(20473,4,7),(20036,4,8),(20822,4,9),(20620,4,10),(20326,4,11),(19918,4,12),(10266,5,5),(20807,5,6),(20804,5,7),(21012,5,8),(20926,5,9),(20938,5,10),(20993,5,11),(21416,5,12),(10375,6,6),(20746,6,7),(21158,6,8),(20679,6,9),(20781,6,10),(20945,6,11),(21335,6,12),(0x1c09eb,6,34),(10385,7,7),(21251,7,8),(20679,7,9),(20766,7,10),(20996,7,11),(21443,7,12),(14707,7,43),(10184,8,8),(21402,8,9),(21265,8,10),(20855,8,11),(20316,8,12),(10221,9,9),(20580,9,10),(20946,9,11),(21342,9,12),(10355,10,10),(20971,10,11),(21296,10,12),(10472,11,11),(20880,11,12),(5857,11,43),(9922,12,12),(14040,13,43),(34391,14,43),(16728,15,43),(0x258bf,17,24),(0x214eb,17,34),(0x305a1,17,47),(0x4ee79,17,49),(0x19b49,17,50),(0x5c225,17,52),(0x52341,17,53),(0x506ea,18,34),(1717,18,43),(0x4fe63,18,44),(0xc7d7f,18,53),(12743,19,43),(43650,19,48),(33009,19,53),(0x56994,20,52),(0x1e2e5,21,49),(33656,24,25),(0x1afc5,24,35),(0x19f3a2,24,36),(0x638c9,25,44),(0x41fe6,25,47),(34204,25,48),(0x8c101,25,53),(70227,26,46),(99667,26,51),(0x1fc14,27,46),(0x4e74a,27,50),(0x1a719,27,51),(0x8c75d,27,52),(0x39fda,29,36),(32388,29,52),(0xbead8,31,34),(0xa7b54,31,35),(0xb6aaf,31,50),(0x4b45f,31,51),(0xd5d6e,31,52),(0x7c3a9,31,53),(8897,32,43),(0x20385,32,52),(13897,33,43),(0x22e77,33,52),(0x3540a0,34,36),(0x133887,34,52),(0x87c72,35,47),(0x14c806,35,53),(0xb9fe0,36,44),(0x2a3038,36,50),(0x27b795,36,52),(0x20813,36,53),(0x44223,39,52),(7213,42,50),(846,43,43),(29693,43,48),(17474,43,52),(41604,43,53),(0x3111d,44,48),(0x862bd,44,50),(91159,44,53),(0x8e7b9,46,49),(609,49,49),(0x139126,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63308,![2,0,-1,2,-1,1,-1,2,-1,-2,-3,4,1]),(356,![14,-40,-25,15,-22,7,14,16,-24,22,17,-1,-30]),(1445,![34,-13,17,-12,-26,-38,-3,-6,0,19,14,8,40])]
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
theorem conclusion : AffineWireTree.Solves t3212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3212

namespace W113Vega13.C08.N3216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x28af2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x2706a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1c1ca,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,29904,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,12669,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,32662,0x120101010001,[.raw 2 0x37dddfd 13 0x1932012b012a1907012d020904]⟩,⟨2,0x2b974,0x110101021000,[.raw 2 0x35ddf7f 29 0x1320205350531012b32220220041a0a190a1802130a0e320228013719]⟩,⟨2,49532,0x111021000011,[.raw 2 0x357dff5 27 0x12f020a3705360f3505300f2d012b32241423021910180a112d17]⟩,⟨2,91480,0x110101021100,[.raw 2 0x35ddf5f 10 0x1320202040133022204]⟩,⟨2,16862,0x110101021010,[.raw 2 0x35ddf77 23 0x1320201040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x23d12,0x1001200111001,[.raw 2 0x1f7f57d 8 0x134020135020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3216.length) := [(2090,0,0),(2586,0,1),(3139,0,2),(2368,0,3),(4561,0,4),(1785,0,5),(4335,0,6),(2449,0,7),(3574,0,8),(2334,0,9),(3325,0,10),(3604,0,11),(2361,0,12),(1312,1,1),(3507,1,2),(2722,1,3),(3089,1,4),(1698,1,5),(5060,1,6),(2741,1,7),(4102,1,8),(2528,1,9),(4025,1,10),(4290,1,11),(2409,1,12),(0x3f372,1,24),(0x261249,1,34),(0xd09bc,1,48),(21890,1,49),(91092,1,54),(0x9565b,1,55),(1059,2,2),(3764,2,3),(2454,2,4),(3471,2,5),(3484,2,6),(3146,2,7),(3184,2,8),(3761,2,9),(3434,2,10),(4371,2,11),(2992,2,12),(0x3aab3,2,45),(0x1cbbf,2,50),(0x1b92e6,2,53),(2026,3,3),(3580,3,4),(3930,3,5),(2871,3,6),(3608,3,7),(3893,3,8),(3105,3,9),(2315,3,10),(2856,3,11),(3918,3,12),(0x2dc35,3,24),(0x286e64,3,34),(87957,3,43),(2152,4,4),(3947,4,5),(2009,4,6),(3518,4,7),(2537,4,8),(3401,4,9),(2374,4,10),(2180,4,11),(3439,4,12),(1636,5,5),(3735,5,6),(3225,5,7),(4408,5,8),(3319,5,9),(2598,5,10),(3454,5,11),(3020,5,12),(1056,6,6),(3846,6,7),(1833,6,8),(3488,6,9),(3764,6,10),(2467,6,11),(4067,6,12),(0x133d2a,6,53),(1758,7,7),(4076,7,8),(2913,7,9),(2512,7,10),(3515,7,11),(3462,7,12),(1135,8,8),(3831,8,9),(2939,8,10),(2436,8,11),(4089,8,12),(1428,9,9),(3803,9,10),(2911,9,11),(2694,9,12),(2247,10,10),(4253,10,11),(2750,10,12),(1123,11,11),(3696,11,12),(20957,11,31),(98190,11,39),(1525,12,12),(0x4d80d,12,31),(0x4d5770,12,44),(4480,13,43),(60650,17,36),(0x44fd8,17,39),(0x43a90,17,44),(0x8ee64,17,54),(19770,18,43),(0x23450,19,25),(7896,23,43),(30176,24,25),(0x190a4,24,26),(0x2193b,24,35),(0x4f77c,24,36),(6690,24,39),(0x54e74,24,44),(52724,25,34),(2141,25,43),(6126,25,48),(81095,25,49),(18638,25,51),(0x3c9c1,27,35),(46692,27,45),(0x45bfd,27,53),(1788,28,43),(3692,29,43),(0x1518e1,31,34),(0x4a9b4,31,35),(4345,31,43),(0x55d24,31,45),(0x13ece3,31,49),(0xf33df,31,50),(0xb15da,31,53),(0xeda6b,34,44),(0x2c7a0,35,52),(0x236efa,35,53),(0xf03a2,36,49),(0xac89b,39,50),(0x10e859,39,53),(31426,42,51),(391,43,43),(37548,43,47),(21985,43,52),(83536,43,53),(56729,43,54),(0xdf668,44,48),(0x38ce6,44,50),(0x21e45d,44,53),(0x105690,45,54),(0x345e9,46,54),(0x2174b,49,54),(40413,50,54),(97181,51,54),(6307,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(349,![26,40,-6,-8,-25,23,-29,4,-28,-3,19,-17,7]),(1102,![29,4,-40,4,-20,4,-4,8,17,10,-24,14,40]),(920,![1,-26,-40,0,-19,30,-21,-1,-2,11,30,-11,-33]),(2026,![2,0,21,10,-1,16,-34,23,-20,15,-9,-40,21]),(1456,![8,12,-7,13,3,0,3,22,4,-6,-40,5,31]),(786,![14,-30,-26,7,-14,-16,20,2,-10,40,-1,10,3]),(813,![12,34,-6,-40,-12,-13,14,12,-12,4,8,-5,4]),(36759,![3,1,4,2,-2,0,-4,0,-3,2,1,-3,3]),(247,![24,36,-28,10,-7,7,-8,18,-19,29,-40,25,31]),(472,![2,-24,-40,26,-12,5,-1,-1,-12,15,18,11,-30]),(5,![30,40,-5,-30,-28,-30,25,-22,-11,-19,37,34,-13])]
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
theorem conclusion : AffineWireTree.Solves t3216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3216

namespace W113Vega13.C08.N3217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3934ce075092f61fbeed8,0x210010001111,[.raw 2 0x3df7f55 8 0x136020137020c04]⟩,⟨2,0x12152c0db5ab2b6d0eb50,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x47b558d75c9641ba9b48,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,0xe079cc67659b5e9e4ee8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xa29c238b263c20d9da8,0x110020001111,[.raw 2 0x35fff55 29 0x136027d37193519307d2e322d022b022601c8241e193218141101c817]⟩,⟨2,0x4a5835937166fa6aec88,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x786cd99014a398665fb8,0x102101110000,[.raw 2 0x37dd5ff 8 0x137020131020304]⟩,⟨2,0x1895c595c9b8a8a72928,0x201101110000,[.raw 2 0x3f5d5ff 8 0x137020136020c04]⟩,⟨2,0x23d60b53e330973b33d8,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x137020c04013602]⟩,⟨2,0x2d954e82be192ba65b5f8,0x120101010001,[.raw 2 0x37dddfd 13 0x1932012b012a1907012d020904]⟩,⟨2,0xafb02bb8fce1f5c117e0,0x120101011000,[.raw 2 0x37ddd7f 21 0x132023c31012a012946220a200a1a0a160e157811]⟩,⟨2,0x11082b227e0d54510c20,0x1001121110000,[.raw 2 0x1f5d5ff 29 0x7d37193519307d2e322d022b022601c8241e193218141101c817013602]⟩,⟨2,0xa6fe152620a64cec8ad0,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,0x93c1b11b9108ac023b0,0x110101021010,[.raw 2 0x35ddf77 23 0x1320201040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x7d86a3fad06b17e7bad0,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3217.length) := [(0x2bc28ea876a9e205e13c0,1,42),(0x9f9ff0904a9d73f2b7c0,3,38),(0x6c35a162b1a70526610b0,12,19),(0x1cd9b54c682a347820d50,13,31),(0xd16c134e2f530741c20,13,52),(0x5b6d1c3c05b7b2d5c858,13,54),(0x17e845057dfbac1d72f0,14,14),(0x6dd8aa120f782b9f4448,14,51),(0x138dada64da6bac600d88,14,54),(0x1b50ec72a62ffbbd80e8,15,54),(0xd11253d49cabb2914810,16,17),(0x48e93e27bbf0237f49b6,16,43),(0x18c950a521094fb0036b8,16,45),(0x12d500dadc0b9412145e0,17,17),(0x3f6c2fad3125014398cb0,17,33),(0xf21bf1c81719c0877d50,17,49),(0x12faaaf09e5d758c5f90,17,50),(0x1ca91a1ca28258752ecb8,17,51),(0x101ec8983553b8f94d2b8,18,48),(0x7db59b36cad23c93b118,18,50),(0x89c974bd429b36a30860,18,53),(0x85fb48b7fd21fdd6e310,19,19),(0x1140822521f39c12692,19,43),(0xfb783ae30e13a045eee0,19,53),(0x4a0d1c5c9231ffa1a25c8,20,45),(0x3d969e5749432082be228,21,49),(0x1055755503c24baeb6d6,22,43),(0x37506b8c033ce32bcb7c8,22,45),(0x3e8e8345c50ca7d73b5d8,22,48),(0xb1b4b22ab8a9b52ae3f0,23,35),(0x10bf6916ffa43fbadc620,24,26),(0x82605ec39380b5cc4060,24,30),(0x22b94333e844cedb91620,24,31),(0x738312948b00e8569bb0,24,33),(0xf68fe00229642c254e00,24,39),(0x453add63b90f485416f0,24,45),(0x793901a8c367ab6e70b6,25,43),(0x9cd2fa5288e8751655f0,25,52),(0x1382865ecbcad9ba46ed8,26,51),(0x69d205cda6ed7bf1280a8,26,53),(0x105579ad140bad1605a90,26,54),(0x33b94384e5326785fbc20,27,53),(0xa5f7f19508c20542f50,28,43),(0x223505cca3ff35f78d1e0,29,36),(0x116dcbb20fc0619347e2,29,43),(0x230328d13406ba153e808,30,50),(0x3413a2f2b6a407d512e2,31,43),(0x10eb63294a6ff7a3553588,31,45),(0x75d6b235d629ec6b3a750,31,48),(0x30c6cd504a0d0a8670560,31,49),(0x260821e6f6e8c156cecd8,31,50),(0x242224d108ccf993ac0,31,51),(0x5c2832560ff6ed3cfca70,31,53),(0x448a0e35f7fbb3ad39d70,31,55),(0xbbd9ce05edbcea610f90,32,50),(0x244f0b933384568e19038,32,55),(0x70467cb3a2294e80469c,33,43),(0x178836831d15b01793e38,33,45),(0x441a2fe4abc18eea0da08,33,49),(0x91bbe8b129b411fcb6048,33,53),(0x703ac413b743c4eca0a8,35,42),(0x1476bd042d2df26d0080,40,52),(0x19b220fab87e013c098c,40,54),(0x54034dad082ecc18e5f,41,43),(0x4406a30fb4e7017f9b2c,42,45),(0x43522ef8272a395b3f0,42,46),(0x1950a822fcf935052ae8,42,50),(0x400d35f852e02f8942ec,42,53),(0x27b73d74ba85f26f1ad0,42,55),(0xffe910a92065b69b19,43,43),(0x3105e26b32bd34a051a6,43,45),(0x7b98968abdba8c2ef178,43,50),(0xb7eec8613f07a60b7e7c,43,54),(0x345b9835f59a50de0e3a4,46,48),(0x5ad623721ad86bf2a428c,48,52),(0x298a938dc6fb617762258,52,53),(0x10fa5c7d53e0da2458800,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3217

namespace W113Vega13.C08.N3220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x44cd0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,93027,0x110101021100,[.raw 2 0x35ddf5f 27 0x13202020419381935012b282314220c1a04190a180a13020d4115]⟩,⟨2,0x18e5c,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x20034,0x110101021000,[.raw 2 0x35ddf7f 29 0x1320219351931012b28230a2202200c1a02190a180a13020e32023719]⟩,⟨2,24437,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,7496,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,51335,0x121101010001,[.raw 2 0x375ddfd 35 0x2933402ac3201963102ac30112b0c2a0a263c2001e61d321b0a183c1107e819012d02]⟩,⟨2,43032,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x352bf,0x1001200111001,[.raw 2 0x1f7f57d 8 0x134020135020204]⟩,⟨2,11882,0x1001010120011,[.raw 2 0x1f777f5 27 0x19381935012b282314220c1a04190a180a13020d41150132020204]⟩,⟨2,26279,0x111021000001,[.raw 2 0x357dffd 27 0x1300205361e35192d012b322402210e1a0a180a11021028013717]⟩,⟨2,9809,0x120101001111,[.raw 2 0x37ddf55 31 0x13702018238053641350a2d032b0126018c230a221620041d1a1818115019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3220.length) := [(1386,0,0),(3577,0,1),(2612,0,2),(3918,0,3),(3985,0,4),(4452,0,5),(3059,0,6),(3893,0,7),(3918,0,8),(3626,0,9),(3460,0,10),(3136,0,11),(3017,0,12),(1303,1,1),(2590,1,2),(4898,1,3),(3153,1,4),(3538,1,5),(3135,1,6),(3584,1,7),(3330,1,8),(3568,1,9),(4627,1,10),(4016,1,11),(3227,1,12),(0x476a8,1,24),(0x95856,1,48),(41,2,2),(5391,2,3),(4000,2,4),(4977,2,5),(2831,2,6),(3906,2,7),(3736,2,8),(4345,2,9),(3442,2,10),(4084,2,11),(2700,2,12),(0x512c10,2,45),(0x52db92,2,53),(0x538f8,2,56),(345,3,3),(3893,3,4),(3242,3,5),(6256,3,6),(4218,3,7),(3613,3,8),(4556,3,9),(1384,3,10),(3119,3,11),(5373,3,12),(0x5df00,3,16),(0x4eda66,3,34),(76873,3,43),(1658,4,4),(3207,4,5),(3615,4,6),(2911,4,7),(3700,4,8),(3531,4,9),(4253,4,10),(4202,4,11),(3438,4,12),(1309,5,5),(4272,5,6),(3490,5,7),(3405,5,8),(3416,5,9),(3782,5,10),(3957,5,11),(4349,5,12),(253,6,6),(2865,6,7),(3869,6,8),(2308,6,9),(6031,6,10),(3533,6,11),(1453,6,12),(0x216d7a,6,53),(943,7,7),(3622,7,8),(3930,7,9),(5399,7,10),(4384,7,11),(2601,7,12),(1616,8,8),(3467,8,9),(3728,8,10),(3804,8,11),(3728,8,12),(1160,9,9),(4670,9,10),(3187,9,11),(3285,9,12),(151,10,10),(3218,10,11),(5747,10,12),(1063,11,11),(3442,11,12),(0xe87ae,11,36),(0x5626b,11,45),(0x1017b4,11,51),(0x30d0d,11,54),(0x84306,11,55),(844,12,12),(42517,12,43),(17527,13,43),(17709,14,56),(0x24761,17,18),(50707,17,26),(0x78f6e,17,31),(48801,17,48),(0x65fe7,17,51),(0x24a83,17,56),(3068,18,43),(91818,19,24),(11653,19,43),(0x1b0f1,21,56),(6380,22,43),(5191,23,43),(57262,24,35),(0x6f786,24,36),(58739,24,45),(55008,24,54),(64385,24,55),(0x6a11d,25,56),(970,26,43),(9871,26,54),(17156,27,43),(8318,29,43),(51622,31,43),(0x69797,31,45),(0x32269,31,50),(0x7b62d,31,53),(0x170a0e,31,56),(0x5dd84,34,50),(0xc6b9d,34,51),(88699,34,55),(0x2ad142,35,36),(0x40514,35,49),(0x229b71,35,53),(0x58f6c,35,55),(0xf5322,35,56),(0x207bd,36,44),(23229,36,48),(0x12994a,36,50),(64239,36,56),(0x15a491,39,53),(40874,43,46),(2352,43,56),(0x7017d,44,53),(0x84b17,45,49),(0x7a025,45,55),(0x677c5,48,53),(0x1b342,48,54),(0x8e586,50,53),(0x299eb,50,55),(0xe116f,53,53),(0x142702,53,55),(0x111097,54,56),(0x2332f,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(22457,![1,1,-3,3,1,0,-1,3,0,-1,-4,4,4]),(567,![14,24,40,-27,-1,-9,14,-13,-7,-4,-9,20,16]),(494,![27,-20,2,32,-23,-25,-15,-33,0,1,37,40,-5]),(1650,![2,-9,-30,-17,-1,8,31,-20,-8,40,-9,17,0]),(1902,![6,27,-40,13,1,19,5,-13,15,-4,-23,4,21]),(121,![13,-6,13,-22,-3,-19,40,26,-10,2,-29,2,39]),(2663,![9,-1,40,-8,-11,-15,0,-18,-5,-10,32,-12,-9]),(804,![7,23,24,-40,4,-7,29,0,13,19,-32,-9,19]),(1169,![28,21,-35,-22,-36,-19,-29,31,-40,26,30,-33,40])]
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
theorem conclusion : AffineWireTree.Solves t3220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3220

namespace W113Vega13.C08.N3223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xae94d9e9f75cd0d7381e0,0x110012001111,[.raw 2 0x35f7f55 12 0x13a01380131020308013602]⟩,⟨2,0x922898ed925c75e563ef8,0x110012000111,[.raw 2 0x35f7fd5 12 0x13a01380131060136020304]⟩,⟨2,0xf403d24005586db328530,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x9ea249e885954d46d317c,0x121101010001,[.raw 2 0x375ddfd 33 0x7d390196343232193101af30072b022a0a260a2001821d0a180a1103f419012d02]⟩,⟨2,0x852f9895cfdc4fdedee0,0x1001102111000,[.raw 2 0x1f5f57f 12 0x136020304013a0138013106]⟩,⟨2,0x344cb79d2668d506787a18,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,0x2f085e69a2de7da54f0760,0x110021000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x61057c394c1d9e35a5f74,0x110012000011,[.raw 2 0x35f7ff5 12 0x13a02013801360131020308]⟩,⟨2,0x2f70ee4937e2e2f0f6ad4,0x1001100111102,[.raw 2 0x1f5f55f 24 0x4b3919376434062b012a281828160a14321101e113013a02]⟩,⟨2,0x3d5a28b8dc3684bff30a0,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a0229032614210a1f1e1a66180a140a12029813013a02]⟩,⟨2,0x17eb503843c376cb4304fc,0x110101021000,[.raw 2 0x35ddf7f 31 0x132021e3814353231012b28230a22021d0a1a04190a1808130210020e371b]⟩,⟨2,0xa13e0f9f72c54d77d5530,0x1021010000111,[.raw 2 0x1f77fd5 30 0x13102193632353c32322d192c022b32231820181c04190a120e1001aa19]⟩,⟨2,0x1ad3ea2ba8987bf7263500,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1689c2ffe34a6813e4d3cc,0x120011000011,[.raw 2 0x37f5ff5 27 0x13a0219362d322d31022b28220a20021d0c1614141411020f4b17]⟩,⟨2,0x2a7b2c3c68ecce4a52680,0x1021010001111,[.raw 2 0x1f77f55 37 0x13102030401c83601af350196321930082b032a01c82302ac2250200a1d14101e0e02f719]⟩,⟨2,0x1288ddef07af5d50c92c60,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xcd93d5947282597e3b180,0x110101021010,[.raw 2 0x35ddf77 23 0x1320201040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x756b0bc8d584b4940b394,0x1001010120011,[.raw 2 0x1f777f5 12 0x13302220401380132013106]⟩,⟨2,0x143880e4b29c0d4f062ab8,0x1021100111100,[.raw 2 0x1f5f55f 27 0x19362d322d31022b28220a20021d0c1614141411020f4b17013a02]⟩,⟨2,0x545ef118be44f504f1edc,0x110010200111,[.raw 2 0x35f7fd5 14 0x13a013801310222080136020304]⟩,⟨2,0x6e98d7b130a1b2c3ea28,0x120100111100,[.raw 2 0x37df55f 12 0x13801320131022208012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3223.length) := [(0x2d3a6483c9f4febb794f0,1,41),(0x15b9de5a9b66fb4a480490,1,42),(0x530f2d155c4a79893e5d98,11,18),(0x7acff8dd26510c9df6b84,13,43),(0x1e0c059f08ad38c02a051c,13,52),(0x9f65510b7534ebdf0f89b8,13,55),(0x1a54592addd786ddcccbb0,14,14),(0x63e9b080d7f84081caad8,14,19),(0x908c69eb56c676e46e88,14,26),(0x337d48cc6695bf2d62250,15,43),(0x120e469eeefc7d1cf0f890,16,16),(0x14f5acfc512e0541bec110,16,26),(0x340202293356e384552a00,16,33),(0x84e402c03410926b7fa0,16,43),(0x10fdf2af5faa5943b7d840,17,17),(0x1b675b87a85ad2d5598240,17,19),(0x144a1b7852ee87275f16e,17,43),(0x13fd0079e23a9a572ffc8,18,29),(0xbff165244f8dfe60a335f0,18,35),(0x58afb3b771ed112eb0128,19,19),(0x3c4d9bc04826e8fb6e01e8,19,51),(0xeb9d78c0e40602b7a9d0,20,20),(0x29e477b346d6b9aad0c248,20,24),(0x140e933dbde14c209bedf4,20,39),(0x46c96b1b36e5e1acca5878,20,45),(0x780b474d5c07fcafa1cd4,21,53),(0x116b1b37133a9276c0cbf8,22,22),(0x49e8f32e423f09ca69d7ec,22,48),(0x3c20eb1ef219d164d2458,23,29),(0x258c0a6b3403586d9da638,23,34),(0x9e3a2ff29e15dd9b3e74c,23,53),(0x10fc6f9dc825844cea0910,24,24),(0xe41dfa5c3622dfea22bc4,24,39),(0x620b0d67ee9ee8dd86fa0,24,43),(0x379be18f584f4daa36fa04,24,45),(0x47815be510ecc559e607b4,24,54),(0x183e8caeb69ac1601f28e0,25,29),(0x36d0e8fcf9e386e362220,25,43),(0x12c605359a01ac36ced31c,25,49),(0x161adc19a5fce9220cefc,25,53),(0x1a7dd22cd2376a9f4326c,26,43),(0xfd013e8146476c2b41f44,26,46),(0x1f7305a9ace157cfc2f14,27,50),(0x1fd3c8ea10db0fef36e8e0,27,53),(0x224cb037818d6a49673c48,27,58),(0x4db1ee67cf4f675e118c00,28,50),(0xc5b591011504d4942124c,29,50),(0x176d6466ab73b6411d6490,29,54),(0xee4eb7f74eb6ba3e52b2,30,43),(0x26d925dc8864d521d13d24,30,53),(0x69a96fb05155a4f6db670,31,43),(0x2dd7abc3971b2d0615facc,31,45),(0x8e65b20d3d31f4405d6054,32,57),(0xa04abe7dd377f170de68c,33,53),(0xf9fab68857afede19be14,33,57),(0xaf3ad5952b8e0611b54c,34,40),(0xf3fa1f562d1a16974f4bc,35,42),(0x2e51262a9e160c6234d1c,38,52),(0x899c91e7b10883f66b11a,38,53),(0x2b6c3bc8c5835ac02fa80,38,54),(0x46308f2ca1a64c6d0e54,38,57),(0x3812fd84200a95e4eb106,41,53),(0x1b0c232f647f870810a58,42,45),(0x1da213a53fec9cfe05bd2,42,49),(0x38de8fa3f759e72bb79b8,42,50),(0x2ee102864f0868564ef94,42,51),(0x4077436c44e2916de9c9,43,43),(0xca6db7a1323890301cf36,43,44),(0x149f516ba82d5ca2d8e01,43,56),(0xb15905c52b2966a72d90a,48,48)]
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
theorem conclusion : AffineWireTree.Solves t3223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3223

namespace W113Vega13.C08.N3224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x84791721673ef55467e,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0xfe33661750cb2ab8790,0x110211000011,[.raw 2 0x35f5ff5 21 0x3c2350c2b062a0129461f3c163c1203db0f013a02]⟩,⟨2,0x7cfa63dba67b2753ea8,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013a02]⟩,⟨2,0xa3cb5bf7f783669186c,0x100101111200,[.raw 2 0x37dd57f 6 0x13802013102]⟩,⟨2,0x6a49aac1c69cfadc0e,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012f02]⟩,⟨2,0x28534c2e96357052364,0x100102111100,[.raw 2 0x37df55f 6 0x13802012e02]⟩,⟨2,0x146ecd1e492d3a469820,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,0x4339311a8ef736b377a,0x121101010001,[.raw 2 0x375ddfd 25 0x193a7d397d341932019630062b012a0a266e1d03a913012d02]⟩,⟨2,0xbc3b4366548873eaba4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x267673a5d80abf5d6d0,0x1001200111100,[.raw 2 0x1f7f55f 21 0x13a0203c2350c2b062a0129461f3c163c1203db0f]⟩,⟨2,0x4f4522c3f410a651b6e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1eed2b5582ecb386132,0x110101021000,[.raw 2 0x35ddf7f 31 0x132021e3814353231012b28230a22021d0a1a04190a1808130210020e371b]⟩,⟨2,0x10b4146ecd38ed31f48,0x110211000001,[.raw 2 0x35f5ffd 10 0x130022404013a020104]⟩,⟨2,0x43f7156974fb1ddbcf8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1e0eddd691f3670adac,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1340201380135013106]⟩,⟨2,0x4f6461f0e593f96f5ee,0x120101000111,[.raw 2 0x37ddfd5 16 0x13902013a013301320130012d02220c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3224.length) := [(0x2878cd088a6f69e38ddc,1,14),(0x50febbd3ea050a380490,1,18),(0x6f75f10870e4cffe8144,1,31),(0x57298c9d6f1d8091d720,3,16),(0x1dde205ac8956cad1268,3,19),(0x21c8faecb7f77b40a810,11,17),(0x613e1c7c25ee3f6762b4,11,18),(0x3e674fa88a94ef9958c,11,51),(0x532462dcce6af9f065f6,11,55),(0x2c93d574615aa32f738,13,43),(0x4ea612e338ba5cb24dc,13,53),(0xc655c72983f35c256ee,13,55),(0xe2b501676a2a4981b8,13,57),(0x5f748029b28e8d637f8,14,14),(0x1e736216f8b5f1fdf66,14,43),(0x49420401ea5be7d9a1c,14,53),(0x284ae3bd6d51639b0b1e,14,57),(0xd3d6929a4d612096f4,16,43),(0x1501df584cad41181562,16,45),(0xb10acac23a4c150a980,17,17),(0x131c5237b6925e4ebff0,17,57),(0x229176cc3542524a28d6,18,50),(0x286696bc205feeb2208c,18,51),(0x45700d8227adf74aec84,19,35),(0x1240d633d5ee054826c,19,43),(0x9498d67a74b08f0bbc0,19,50),(0x12f3aaf26035010aa1ba,19,51),(0x1281977a05e13103cb00,20,35),(0x1873afd601266f103198,20,45),(0x407e59d603cbb21eda,21,43),(0x11860b4824e0f566e78,22,22),(0x125277ba5458e9d09e40,22,35),(0x12c12f7edf456091ba2,22,43),(0x17fd579371bac34af32c,22,45),(0x31b8b8e389afde6f7e64,22,48),(0xabb33706d9dd00910ec,25,53),(0x15ffb0bf328736c32f6,26,43),(0x153d36b0f48e7954b0d8,26,45),(0x1bb9311dd34d6f19e458,26,53),(0x1e139bb151931db35d5a,27,53),(0x354b284cae2831b52f78,29,35),(0x5384662a021ca1f9c68,29,57),(0x38bb3aead6e44915dc4,30,43),(0xf25681720cb7bb60ce0,30,53),(0x4441aaff7b81dd3b2800,31,34),(0x2c2afaf88b40bc9e2dc0,31,35),(0x31167bd45e322fbf6dda,31,50),(0x158343f8eeae9e9c87c,32,43),(0xd4254f75ccb968e79c,33,43),(0x34947f6b0cc9503d35e0,33,53),(0xfd9428d99f6a267ba06,34,45),(0x16075a63c3aa160e5e2,35,42),(0xb90dd17c8cbdef546d8,35,49),(0x4ea74656d0e8f7c75b0c,35,52),(0x23e92ddf73b898ccf568,35,55),(0x4588da20260ff05617d,38,53),(0x4afef36c3053c32a477,39,45),(0x16850b4a5c60d0faf559,39,54),(0x38761da040954d5c60,40,43),(0x78334286ec1fe253,41,43),(0x73031fe0d60a7320c18,41,53),(0x45b614b72811037302e,42,45),(0x62b13f9e334d363ca7,42,50),(0x3fa0cf31540a704cfc,43,43),(0x2edc6b6c5b79d17f1735,44,52),(0x4225b8b0f3b8a8a2c120,45,57),(0x89371019d81d59e3051,46,47),(0x2d6df0e0ac2fdb1dc98b,46,48),(0x17a4aa982d70bc8eadb5,48,52),(0x25fe032926b959ffe248,49,55),(0x575aded5239db89825a8,50,56),(0xb1c99e43df472f1b7ed,50,57),(0x1f33a7d4454a77ccac6,54,54),(0x279ef6f122e0d57b6835,54,57),(0x7f2cba1e430c6efdc8f1,54,58),(0x173ab243efe10637110c,57,58)]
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
theorem conclusion : AffineWireTree.Solves t3224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3224

namespace W113Vega13.C08.N3225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x90311654a5063e439bc4,0x121101010001,[.raw 2 0x375ddfd 35 0x2933402ac3201963102ac30112b0c2a0a263c2001e61d321b0a183c1107e819012d02]⟩,⟨2,0x663f0983da3b68ca77d0,0x110101020001,[.raw 2 0x35ddffd 17 0x1932012b012a1907013901380131020108]⟩,⟨2,0xbf537d288dc005356590,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,0x12dad6cc56f01bf60a34,0x110101020011,[.raw 2 0x35ddff5 31 0x1963501963201962d0c2b062a012946213c1d3c1303db1301390138013106]⟩,⟨2,0xcb5ad03928be550bfa38,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x1939012b012a1907013901380137013501310a]⟩,⟨2,0x95913084c2824c35010c,0x1001020111001,[.raw 2 0x1f7f57d 27 0x3c2390c2b062a01283c1f0a1a3c163c1203db1101380135013106]⟩,⟨2,0x86a6c1d8c4da124b6abc,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x9905dc36fa1fccfa4e78,0x100101111200,[.raw 2 0x37dd57f 6 0x13802013102]⟩,⟨2,0x4b834d85b383e71fec88,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x5b41ed296a47ff04b68,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1340201380135013106]⟩,⟨2,0x1f28cea7067a85ca2ab0,0x111021000011,[.raw 2 0x357dff5 29 0x12f0241394b3805334b2d032b0298243c1802170210020f1c0e01e117]⟩,⟨2,0x11b720da19bb0470f264,0x120101011000,[.raw 2 0x37ddd7f 21 0x132023c31012a012946220a200a1a0a160e157811]⟩,⟨2,0x3e688fbc84a8e498c484,0x1021010000111,[.raw 2 0x1f77fd5 23 0x1310219363732012b322302200a1e0c1c02190c105513]⟩,⟨2,0x2a05a4347376dde711f0,0x1011010000211,[.raw 2 0x1d77ff5 6 0x13102013802]⟩,⟨2,0x31e7fe5c150c8b6f6078,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12e02013802]⟩,⟨2,0x121adfd8a4ceef534c7d4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x6774c8b4a2cf7ad15eac,0x110101001112,[.raw 2 0x35ddf57 11 0x137021939012b012a1907]⟩,⟨2,0x599cec8c51d1d8bf9b0c,0x110121000111,[.raw 2 0x35ddfd5 21 0x1935022b022a0a210a1f0a1e0a180a0e4b11013902]⟩,⟨2,0x101176bc31c2d6acf3f4,0x1001010121110,[.raw 2 0x1f77757 17 0x139013801310201081932012b012a1907]⟩,⟨2,0xde8cfb3c087401008e64,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139021935022b022a0a210a1f0a1e0a180a0e4b11]⟩,⟨2,0x7bc2395a9b082293d270,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3225.length) := [(0x382ea591d47164857d758,1,16),(0x46e6388c3d3acaa3a758,1,42),(0x6de5f690eb6bf2fb15240,11,18),(0x4bad313a2a2d0d6296610,11,31),(0x5592d069665fad4bcd74,11,43),(0x223c4e07c719b946a58a4,11,51),(0x2de8e053e24a85d432d80,12,26),(0x609053f315644ef070418,12,31),(0x17b81753a7600ce75daa,13,43),(0x3cf62980f4a85b4668f8,14,14),(0x2e9456a9c26b80131020,14,18),(0x4d272ec5d3fa447bee60,14,31),(0xfa63c4328353b1b4cc,14,55),(0x66824cae98173c70b690,16,17),(0x27e6e892ec08b3db02928,16,45),(0x40901e9400faf943939c,16,50),(0xbfdf0de400af1ec7f178,16,55),(0x10b5bc025de9717c64244,16,56),(0x401a93eacf13c775f4e4,16,57),(0x1204b916ec31421a365f0,17,17),(0x18177000c22c6c8b856c0,17,19),(0x355363286d7d42f8a386,17,43),(0x2367a11d267c2b39ee8f4,17,53),(0x2178af5bda50aaf6ed3a,18,43),(0x1286bb550baa4c4c56d4,18,50),(0x24e9656a8b1ac2c33f0d4,18,53),(0x24e84c9f4a8d5dd8e8ee8,18,57),(0x3c34662d082ab8090a490,19,51),(0x66b5f192d0948b9b4164,19,53),(0x6781ebea3cec338b21c8,19,56),(0x17b96c079662b6bbfc260,19,57),(0x23063c92e15f584cc1178,20,35),(0x44ad5070b652a60638f0,20,45),(0x1ebcd929330fc73f87d58,22,35),(0x14637afd338cf7fabc34,22,43),(0x252adb7afd53b6fdeaf0,22,45),(0x6d9c4a59ad3badfbec3c,24,54),(0x17ba1ed68382af5ed52fc,24,57),(0x1887c9daedfb55bee23b4,25,48),(0x14d3cf09935bc7295190,25,57),(0x96328381fbde422f5928,26,57),(0x262e6a9bf871aa1238bcc,28,53),(0x2dfc1e929fb0604fae710,29,35),(0x35099164604c8b751c34,29,43),(0x3dbe2a59df92e0ef47b4,29,48),(0xb423683956cf45236ba0,29,54),(0x1cea69fb831615228cbd0,30,53),(0x361eb3f8add5fa8a36484,31,50),(0xa3dc7762b194ec5a4708,32,34),(0x7301bee92b3d0c48da8c,32,54),(0x5676b118445e38785d2,33,43),(0x8a029c6b5e84eaa9c57e,35,43),(0x360bb45bbe9113d055dcc,35,52),(0x5e15b365adcff26549e,38,53),(0x2c970a8eaf6c22cb356e,39,45),(0x21d76f1ae7f75177f4e72,39,54),(0x62d3e922162c2277f1d6,42,49),(0x2dd1b5d9e5b96ae738a6,42,50),(0x1777a8cb2ea6e4f901ca,42,53),(0x2e75de905a1b2a75c21,43,43),(0x5b62de1e9c9a1920ed3c,43,45),(0x4639f098500ab6ac6902,43,50),(0x62432f3eb260c82cadeb,43,57),(0x6c289197ba12aed6f018,46,48),(0x33f5d64c7e82bdbe80ec,48,48),(0x33218d7922a45967ce576,49,49),(0x4ba5a2b84d9739ed60aec,50,52),(0x200c3da6f247acc1c35e2,50,56),(0x1ea0801d5f2913e3418f8,52,56),(0x111e2703e38cdca352c52,54,54),(0x151f920396226f8a9485a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3225

namespace W113Vega13.C08.N3226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1c0264bd0f03ff602,0x1001200111001,[.raw 2 0x1f7f57d 8 0x134020135020204]⟩,⟨2,0x8df506211551bbc86,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x68794d8af30243c06,0x120101010001,[.raw 2 0x37dddfd 13 0x1932012b012a1907012d020904]⟩,⟨2,0x31d01f134ba385818,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x38521981d869ee55e,0x120101111000,[.raw 2 0x37dd57f 23 0x19363732012b322302200a1e0c1c02190c105513013102]⟩,⟨2,0x290e5e7188468d574,0x110101021001,[.raw 2 0x35ddf7d 27 0x3c2320c2b062a01280a213c1f3c163c1203db1101370202020106]⟩,⟨2,0x14119a34a654418f4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x24ba522152ef29bf0,0x121101010001,[.raw 2 0x375ddfd 35 0x2933402ac3201963102ac30112b0c2a0a263c2001e61d321b0a183c1107e819012d02]⟩,⟨2,0x3d4c1baae02ca0d32,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x21930cc9b865a5c,0x1001010121100,[.raw 2 0x1f7775f 31 0x137020302020601963501963201962d0c2b062a012946213c1d3c1303db13]⟩,⟨2,0x163b0fb0abb2c81d0,0x1001010120001,[.raw 2 0x1f777fd 29 0x41370530022b012a061f021a02170816081202104b1501320202020106]⟩,⟨2,0x798d892b66370856c,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x41370530022b012a061f021a02170816081202104b1501350203020206]⟩,⟨2,0x4b632c48b757381e4,0x1001020111001,[.raw 2 0x1f7f57d 26 0x2ac37062b01283c1f0a1a3c163c1202ac0302c5110135020204]⟩,⟨2,0x6683ab3d65fe118,0x1001010120011,[.raw 2 0x1f777f5 24 0x19637019635062b0129461a3c163c1302c50f0132020204]⟩,⟨2,0x31c22bc89481f1f06,0x110121000111,[.raw 2 0x35ddfd5 23 0x1935022b022a0a210a1f0a1e0a180a0e4b110137020304]⟩,⟨2,0x14e4e3568545ffc1e,0x1021010100111,[.raw 2 0x1f777d5 28 0x64376431192d042b092a2820281d281a50161e151e10039017013202]⟩,⟨2,0xd0da067e90cde8ba,0x1001010121110,[.raw 2 0x1f77757 17 0x137020302020201081932012b012a1907]⟩,⟨2,0x1536c2ca20fdc9db4,0x1020010101110,[.raw 2 0x1ff7757 35 0x12d0202933402ac3201963102ac30112b0c2a0a263c2001e61d321b0a183c1107e819]⟩,⟨2,0x148cf96b07fe23166,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x57b4635fe928c8088,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1370203041935022b022a0a210a1f0a1e0a180a0e4b11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3226.length) := [(0x7ffd61e9378f612f8,1,16),(0x23fe6432c29c32d12,1,42),(0x5e9e8875a51cd3ec0,1,43),(0x11a806d4cd13aa7de4,3,16),(0x156f5f4dbd9bc960a0,3,18),(0x40924149d368afda4,3,43),(0x2f54ccdf56364feb1c,11,18),(0x1a6bda6f4f711fb018,11,31),(0x23e1d2608791f7dd6,11,43),(0x3413f4dcee35646210,12,26),(0x2cfc39e4392e03d730,12,31),(0x233e6ad7f22726abc,14,14),(0x148d668bfc92c580,14,19),(0x1624d8ad380705a64,14,31),(0x1ffc161efd2415aaa,14,43),(0x8c4c8ba78eb5e2cfc,14,49),(0x124041ec2c7705fe0,14,51),(0x5cf0e55461105299c,16,17),(0xde059680ceffa130,16,26),(0x87a736f11bc5db0,16,31),(0x10b35e09cab9e2b6de,16,45),(0x5309f668e2132a038,17,17),(0xa643c9fd70e18d474,17,19),(0x1242c2ecb82da9e144,17,36),(0x40ec499d056274ae,17,43),(0xc86b8ee8d00ea7b2c,17,55),(0xe2daf14c10267aa62,18,51),(0x1551f4a30057e361fa,18,53),(0x21bad403639be5724,19,26),(0xbc397a8ef09954284,19,51),(0x10aae1f775454f5a2,19,55),(0xd4b89a1013b1cd56c,20,35),(0x6957281f9e97af53a,20,45),(0x1405a438a823447ea8,21,49),(0x4e6b2c516017cf180,22,53),(0x69fa87ae285a9d928,23,55),(0x124041ec2c7705fe0,24,54),(0xffe1aa9ff459c26bc,26,55),(0x10c5bd1132b2ed196,27,54),(0x291b697c5a08980d0,28,53),(0x8ffcffea3343c3bc,29,29),(0xbc697f8d3c085920,29,35),(0x93a9679008421162,29,43),(0x529ac8db118e88190,30,53),(0x134d3a87c507cf956,30,55),(0xb1916d1687a66235a,31,50),(0x778695cdba2067250,31,53),(0x19f257a8746e23ee4,31,55),(0x5989ea163479b2610,32,54),(0xc25c69b3870ee200,35,40),(0x385e4dcdc1fbcf232,35,43),(0xeb83df708b0a6f68,39,45),(0x5115a40d3c164d61a,39,53),(0x4e0c7c975ec23e4f1,39,55),(0x253af68ae6edea9b5,42,49),(0x24b77c4a5626e1bbc,42,50),(0x2e42b33990e34313,42,51),(0x1fed345955292c551,42,53),(0x5e3821234523a9e5,42,54),(0x1872398c706b18d4a,42,55),(0x1aabe8311bdd922b,43,43),(0x219b2f64ddf31772e,43,45),(0x7eb09cd561d0c86d,43,49),(0x4e2a7788030406fe8,43,50),(0x3e8eede14fce8690b,43,52),(0x41543ce3784dda220,43,55),(0xaffa18e7db0d6e585,44,53),(0x3cf9a751d48b048564,44,55),(0x575c212013c72b7da,49,49),(0x1f052abcae0d8ceb93,50,52),(0x16a74674097b39d77e,52,55)]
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
theorem conclusion : AffineWireTree.Solves t3226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3226

namespace W113Vega13.C08.N3232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x79802acd5e264c277e6f8ac,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xe87c40d071290d76dd2ea28,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a02012c020c04]⟩,⟨2,0x34213f5058c3621e32c0f9a,0x110020000111,[.raw 2 0x35fffd5 23 0x13a020a320a2e052c021e041906180417021102101913]⟩,⟨2,0x37e4fa2541e451a051fa8c,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013a02]⟩,⟨2,0xec2e9d7f9a7e62ea5f7dc,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x424300ed0b4d9b4e58b5f78,0x110101020001,[.raw 2 0x35ddffd 15 0x1932012b012a19070136020c020306]⟩,⟨2,0x140778a7c97842a05cf7406,0x120100111100,[.raw 2 0x37df55f 31 0x2d397338463514342d322d30012b01b4225220141c1c18261002d919012e02]⟩,⟨2,0x21ffb19291796ba2fcdb4e0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc425c025dec0187502d0f3a,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,0x24d72fa2413e628ea1d0d6a,0x1001121111000,[.raw 2 0x1f5d57f 23 0xa320a2e052c021e041906180417021102101913013a02]⟩,⟨2,0x5818092ba3a284af027780,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x188323dd14bb2cfbdd4b664,0x121101010001,[.raw 2 0x375ddfd 27 0x4b3532340196324b30052b062a0426501d141b0a1802c515012d02]⟩,⟨2,0x31cdcddc2c9b9fc87acfd7e,0x100100111102,[.raw 2 0x37df55f 12 0x13a0135012c022408012e02]⟩,⟨2,0x11f5a81fece695d9d9404a2,0x110010000112,[.raw 2 0x35f7fd7 8 0x13a020134020604]⟩,⟨2,0xb8f34358ab546951f734da,0x100120111100,[.raw 2 0x37df55f 23 0xf3a053905320a2c14240a230219061802110f13012e02]⟩,⟨2,0x2f010be811b6e3c032db5e8,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,0x27ece4e768baccb03fbe364,0x110121001001,[.raw 2 0x35ddf7d 12 0x13002240203060136020c04]⟩,⟨2,0x35f74bafc0758963bd968f8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x9d48fd5c54416e04bc8246,0x1020010101110,[.raw 2 0x1ff7757 27 0x12d024b3532340196324b30052b062a0426501d141b0a1802c515]⟩,⟨2,0xba8c22aaa1b0df769f851e,0x110101021010,[.raw 2 0x35ddf77 25 0x132020104193a1935032b022a012632230a191e180a0e6413]⟩,⟨2,0x115711367a503eb3d981fb0,0x1000100111112,[.raw 2 0x1fdf557 10 0x1350224020106013002]⟩,⟨2,0x126c955883376dc00c4f87e,0x110100021110,[.raw 2 0x35dff57 21 0x13802030405350a300a240220061902180a0c0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3232.length) := [(0x5aa0acc83b73be7dcce6ae6,13,51),(0xb1e5dfcf1cc06154590f8c4,13,55),(0x9fb8926ce6e1366fd56956e,13,57),(0x51ba016a30ab6dbbdbc6270,14,14),(0x1c86feddd6670562da5c12a,14,58),(0xe9eba52a396ce72a5a3734,16,31),(0x184bf893bec761e0a84cfc0,16,39),(0x120d3f0c963199795d7fd46,16,43),(0x1536982a7715c5232b44b3fe,16,55),(0x1574f5f25ea1ebc925ef3786,16,57),(0x55ccc40d81116baaf33f828,17,17),(0x7951e822bd270236727ac0,17,19),(0xe08793edd57741e6f63e156,17,56),(0x89ae4d5605f377bfe3c7480,18,18),(0x1821462060025edcb04c07f0,18,35),(0x59ee3559ebc4a18ddd0de50,19,19),(0x9114336b81d6bb4ff0b804,20,25),(0x3787004d291ff1784bedef4,20,30),(0x14ec83c2c3a96036fba33756,20,45),(0x1671434bff95d65506280716,22,48),(0x208f97d9d1c129bb6f7c5d4,23,25),(0x443130bc1372f087359ed00,24,25),(0xce176b272da50d6adeaeb4,24,39),(0x74ba8465e888075f20fa4,24,43),(0xa81720081d11608d46fe4f8,24,54),(0x328018671170171bcc42fe2,24,56),(0x1edfa7a3fc3dd3cad8f215c,25,27),(0x3fccd8ddaa3328be865920,25,29),(0x789477252d5b48f198d1d1c,25,31),(0x256ad020750d3f6e2807a0e,25,43),(0x41d5819f31db924dc307dbc,25,46),(0xc1a53630f3601150b67582,25,51),(0x24a0d0d94cb0af6971598ca,26,57),(0x86d0532c8ff9cd62ff33e88,26,58),(0x100232da364918cd8cba778,27,48),(0x2036fd95e5dc56f9437277ee,27,50),(0x187eca85e76a8ccd0314e56,27,58),(0x1d9159834c26bd6cf9b0640,28,48),(0xbb07d105e2367e928b3c39e,28,50),(0x780da03c18b2de3b397a,29,48),(0x5841ede88def81c7463a4bc,29,51),(0xf26c238fc8e1cc2b5533a4,30,31),(0x76d922ec60226909566068,30,36),(0x3638b04219431b38c48d696,30,39),(0x118333b748f818de9b5a7a,31,50),(0x76b2cca763b9bd6faa8079a,31,54),(0x54b6a436f3ab6d1e2bf86ba,31,56),(0x5b8811a1dbdfc40c6da0f6a,32,50),(0x9ad5b2620e4a9736f8b25c6,33,50),(0x312e82c5bc219168a960e4a,34,43),(0x7a8de1453db7fffea3e8348,36,38),(0x17b01372df30fd58aaf601e,36,41),(0xa7bd43468284df654cd395,38,54),(0xeffaac8a8240c173474040,38,55),(0x290cb449784889bee4839c,41,51),(0x25fd458c0bce856724e1084,42,45),(0x1cde1464c129524d34405c9,42,46),(0x806ec965294899060dd1ce,42,48),(0x3697c2b178fdd6464024a52,42,50),(0x3a88370bacad1096a97e78e,42,54),(0x26f04bd39d5c79315c704e5,42,58),(0x954d496dc2fe9245c9f170,43,45),(0x1b70d6980223dd875a7dad4,43,48),(0x735cedb4cf1a5dc48e06768,43,50),(0x6f404ad9747e73972f94dd,43,51),(0x1327d295bd444e9ec816026,43,54),(0x2c6accf4ebcd1ebf614cc56,43,57),(0x13c7e77cf6a68d8a0130e12,43,58),(0x13b44a530d57b5cbaf828250,48,48)]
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
theorem conclusion : AffineWireTree.Solves t3232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3232

namespace W113Vega13.C08.N3233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb1af47d3ee51d9f7e68a820,0x110010001112,[.raw 2 0x35f7f57 11 0x13902193a012b012a1907]⟩,⟨2,0x1b253b2c985d9ce5fa54e96,0x110020001111,[.raw 2 0x35fff55 14 0x13902013a013601300224020c0a]⟩,⟨2,0xa2f4d623b5fe118fa25149e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013a02]⟩,⟨2,0x945a747203162c483932c84,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x25285825eb48186535219b0,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x19b360226cda959e7471964,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13a02013902]⟩,⟨2,0x1d3e6c75c3ba914cd39d2c,0x110101021001,[.raw 2 0x35ddf7d 15 0x19371932012b012832090136020c04]⟩,⟨2,0xcb3dccda00975c98da2eaa,0x110101020001,[.raw 2 0x35ddffd 15 0x1932012b012a19070136020c020306]⟩,⟨2,0xb0a6326b25c2f0b69b9cf98,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,0x1eb8031dfc05a4a815650ee,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x6854e0f3f7b1bd087737316,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8e5344cc0d2acbdfe513090,0x120010001111,[.raw 2 0x37f7f55 17 0x13902323a19381930192d012b012a190d]⟩,⟨2,0x3dfed4b06310c9efb2d5150,0x121101010001,[.raw 2 0x375ddfd 27 0x4b3532340196324b30052b062a0426501d141b0a1802c515012d02]⟩,⟨2,0x1ac87306014b8de8afc1678,0x1021011000011,[.raw 2 0x1f75ff5 31 0x12e022d397338463514342d322d30012b01b4225220141c1c18261002d919]⟩,⟨2,0x880d1ea33ceb84b190eb46a,0x120100111100,[.raw 2 0x37df55f 31 0x2d397338463514342d322d30012b01b4225220141c1c18261002d919012e02]⟩,⟨2,0x2d9c78f3cd5ab96d2e139ee,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,0x539213c45a545c6a727fbc,0x1020100111100,[.raw 2 0x1fdf55f 16 0x13a013801350130012d02240c012f02]⟩,⟨2,0x57767e5a65fffc2a7e3140,0x1021101110000,[.raw 2 0x1f5d5ff 17 0x323a19381930192d012b012a190d013902]⟩,⟨2,0x5865b58a978bff4e79f783a,0x110101021100,[.raw 2 0x35ddf5f 10 0x1320202040133022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3233.length) := [(0x19e936779b109f76da4aec94,11,19),(0x10a5640abe216f73825ca666,14,49),(0x107c363b3a97dfb9c2cb939c,14,55),(0x69de8a7133bb317be91b96,16,43),(0x1bf6f37d5784b01a92b1a096,16,53),(0x367d2e07bef8c5b4b6ca87ae,16,55),(0x3d988742eb35ad4c5af5e50,17,17),(0x744f0e2473465bc8d43acc,17,44),(0x1bfd2dcc3c82f87c7e051caa,17,50),(0x6fb4f743ee760bb10ee4432,17,55),(0x7cbe4e328f701e24c98f8f0,17,56),(0xc34f410e4ec9844eaab97ec,18,35),(0xb0aa9bfde48f3c4ec594dcc,19,19),(0x5f95b80c2d75276657cb0c,19,43),(0x3eca329c8d72a1697a66f924,20,36),(0x235075bacd6c76c519a5261a,20,45),(0xfe0b4fc73219dc859246b2a,20,48),(0x1c26fd42a36a721d9e2775a4,20,54),(0x227b9154b2fb7c3df084dce4,21,36),(0xb427a777424d285ae25b582,21,48),(0x3276d2d9987214a49089a7c,21,54),(0xa842152d5b88f63ae965dc,21,56),(0x22104a2c55c559b4d01e7e16,22,48),(0x169662c139f3b998273e1d0,23,25),(0x6d69ff1797b65b03a3f81f4,23,36),(0x212158f207784dd788418308,23,50),(0xc84dda5e8d05e95c5285780,23,54),(0x130cb374355c2518ad4b00,24,25),(0x768642cfab1a8ab5b8e412e,24,39),(0x88435507fde3b6ed01c78f8,24,45),(0x13aed6c0e4a6e4246e163c92,24,50),(0x8cea269ac584828b246b134,24,51),(0x12f81d8c4ee0e048c8a2efd8,24,58),(0x6f97fb5d4355136480ab43c,25,27),(0x2d4a50d68b6487992c2dc06,25,43),(0x1ece5b0f42e2384d25615b8,25,48),(0x1318d4dd07054c72814ab440,25,52),(0x11728806c747edd73708156,26,57),(0x136ace2d3b5b199f1fd3d168,27,51),(0x23becfc3ec9631c0a54f69c,28,35),(0x109b276abfca9a01428257bc,28,50),(0x1ab3dfb0832a89c025aab2e0,29,35),(0x19fb751e7b74793137c790e6,29,48),(0x131c1f61edbeb32b23994658,30,36),(0x7ec3b67d23edc926832ddca,30,54),(0x195e76c0b222c1368cc78a3c,31,45),(0x233af7c8ae1ea6f389a3c8ac,31,50),(0x39b53fffa553f4884317e3e,31,51),(0x46d97a233e538f2b09282cc,31,54),(0x5e196eb2d6ed399c3d1229e,32,50),(0xf63d88e4452fbe23959ea60,32,54),(0x357353233aeb4dc8779ef3a4,33,56),(0x5118a58a91f13fa04da7a90,34,43),(0x966a8bb1da15ee4d30cae14,36,41),(0x2f2abb205c8843b1cee119e,36,43),(0x65f61ff796554d5da4b68b,38,58),(0x2dc1242f45e8036167c0580,39,54),(0x1bcc7a6c2b252200acef243,42,45),(0x1d5d151b874e94848752c2b,42,46),(0x408f67fb7d39945c67b29a7,42,50),(0xde024c45dd09cd62a1c64a,42,51),(0x39a39d1f153a99adc6f460e,42,54),(0x1a8cb7e3ba000135179f89a,43,44),(0x5735cfa887c948b9baafe2,43,47),(0x24cfabce46348f8648e4434,43,48),(0x559c9e14c8066e85311419d,43,50),(0x4e95bd464b5d48ec7c76132,43,57),(0xb8ed5c41c0f75eebb91be76,44,44),(0x968b1281385b0545fa8f46a,48,52),(0x89ae4ffb0bf10708e4c89d16,48,55),(0x52aabfa6b63501e59234bdc7,48,58),(0x221b1ff732d5895f9a7e4f07,51,51),(0x1a617fb00ac2d0b635815427,53,57)]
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
theorem conclusion : AffineWireTree.Solves t3233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3233

namespace W113Vega13.C08.N3235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xc90d9bd9d90ef61598a7c,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x1390202933a082b032a281f0a1b281628120a1002ac11]⟩,⟨2,0x70fb3719bffdc4fb31f3f4,0x110210001111,[.raw 2 0x35f7f55 23 0x2933a082b032a281f0a1b281628120a1002ac11013902]⟩,⟨2,0x3f37030db92d5b30aadefa,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0xa9bbb89669689446a42444,0x110210000111,[.raw 2 0x35f7fd5 13 0x193a012b012a19070139020304]⟩,⟨2,0x5abd654598309d107f9ed0,0x110120001110,[.raw 2 0x35dff57 33 0x13a027d3904bf3003c22d1a2b082a032601fa240284193218501701b41107cf17]⟩,⟨2,0xb8ad6d9e009b2fcfc5d34,0x110210001110,[.raw 2 0x35f7f57 26 0x13a0204bf397d37019634112b0c2a0a213c173c153c1206eb13]⟩,⟨2,0x88a09741f61ecf6ba15958,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x7d6056a929043b2380d964,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3bd720d99b6397fd950712,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x72fe82af0c2edb9af9a4b2,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0139013506012f02]⟩,⟨2,0x2446ea49c65d815abb7da,0x112011000011,[.raw 2 0x35f5ff5 10 0x12f02013a0139013506]⟩,⟨2,0x26f748b4a43bc7b662de22,0x110101020001,[.raw 2 0x35ddffd 24 0x1932012b012a1907013a013601350133012d012c020c020f]⟩,⟨2,0x668ddf7816896fd9c5d02,0x110101021001,[.raw 2 0x35ddf7d 15 0x19371932012b012832090136020c04]⟩,⟨2,0x1b4557bd34a186e83000f6,0x110101021100,[.raw 2 0x35ddf5f 10 0x1320202040133022204]⟩,⟨2,0xba35c95d45671ab18d7ef0,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,0xe6eccca19f14eac4faf8a2,0x1001021110001,[.raw 2 0x1f7d5fd 33 0x7d3904bf3003c22d1a2b082a032601fa240284193218501701b41107cf17013a02]⟩,⟨2,0x3b71c2b9750e14c085150c,0x1001201110001,[.raw 2 0x1f7d5fd 26 0x4bf397d37019634112b0c2a0a213c173c153c1206eb13013a02]⟩,⟨2,0xb175836d3d5493d0dabeda,0x120100111100,[.raw 2 0x37df55f 30 0x1e3a3738373519321930012b6e222c200c1c0a181410020f01c319012e02]⟩,⟨2,0xf6e076924fff9180bea4,0x1020100111100,[.raw 2 0x1fdf55f 40 0x1af3901af3802c535019634039032019631323003c22d042b092a0390243c20321804d81b012f02]⟩,⟨2,0xcc82bd846adf917241598,0x121101010001,[.raw 2 0x375ddfd 27 0x4b3532340196324b30052b062a0426501d141b0a1802c515012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3235.length) := [(0xc8e5de5cc28e16307b4db0,1,16),(0x160f1a6454d80de7425014c,11,18),(0x521c42155566f72c41f6824,11,19),(0x2e61c22bbbd3fc3af23ee0,13,43),(0x2e2d6970756d00aeeb695c,14,14),(0xc095089dbd8a47ad93b622,14,46),(0x195e6e912c57aede6a26492,14,51),(0x19a5bf28b7fe8f3697b97c0,14,55),(0x33f90e7c39d1fe0cdef35e,16,43),(0x10d117b72689627e657efbc,16,45),(0x3574851f34cb1562ed09b60,16,53),(0x591874e858604fc15249ac6,16,58),(0x586710e007dcb99cb46028,17,17),(0x6d3030a9a5773e8195908,17,50),(0xc161d2d8000fbe2f89cbfc,17,53),(0x272b11d0cde45a0e18bf6dc,18,50),(0x3a027a65c5bbcc1b687b78,19,19),(0x1eab27c299ebd2829329b7c,19,35),(0xd7df64639df8222365bb10,19,56),(0x18dc11ba3e4b6680b81e160,20,35),(0x193b098f803a51e7f1b4154,20,45),(0x47c6207c50d19ae429959a,21,48),(0x3fba3b972532dfe2ec53ec,21,54),(0xd81574f6e0a891cd9e3238,22,35),(0xa46991a6abce97569f6a4,22,43),(0x17045be861f767577bbd72,22,45),(0x1d175eb8a1fa5d2d58b7500,22,48),(0xa62c31df08449935b8b1a,22,58),(0xaa8136cf2d8a308d95d98e,23,54),(0xd0c0b94c6c4c6003232f86,24,45),(0x9185adc38dfe89cdb16734,24,50),(0x97e99516c204e013fe4b3c,24,53),(0xd39124ec50938148f624a2,24,55),(0x208de228ed9fb930f89e8d0,24,57),(0xa8d603f3f6ae05f2c387c,25,43),(0xb155d740e152ff29b36c54,25,48),(0x818abacc57082af4c939b8,26,35),(0x1d58bfe4c9893716fa784c,26,43),(0x4cfc56e9f3bff9b8d78dc,28,43),(0x110d64a6f48e35edb506c72,28,50),(0x132b9e49d64c55aad85ea0c,29,35),(0x27bf69004c9a7e8944152,29,43),(0x62dd6657dd51ab58c958ca,29,48),(0x1cd9c19bab560204d71cd4,30,43),(0x65b2797f2241cb06cd4e66,30,54),(0x9a9f930ff830015e1844b6,30,56),(0x264ec9c754455a1ec54bd74,30,58),(0xa4ede3cfdb5193ed749ec,31,43),(0x1380b1e8eebd9ac43142476,31,48),(0xb82ae436515757f2ac9748,31,50),(0x83f340a1dc359085631632,31,51),(0x1aa4b52ad593277dbf83eac,32,50),(0x12f967fcb6bbad9c52e46f4,32,54),(0x1c7ac913771cfebd17176da,32,57),(0x6fcf1b9ad0b8448470dca,33,43),(0x3e336cb12284dba2b050e0,33,48),(0xa99c537b93202eea873836,35,52),(0xe40f54de5cafe93efdc68,38,55),(0xa835e7030c903d5eb99f64,39,54),(0x192e27b727a546c7c419ee,41,58),(0x49568349939fb4576af085,42,45),(0x1f874c416a0da9ef52d254,42,46),(0x240b1f640b742b6f0fe88b,42,50),(0x5e35e267e1c35e6316329,42,54),(0x2741c2cf448dd2c3117dd6,42,56),(0x1ac550219e780f697627e5,42,58),(0x3172d9818a1460a110ea5,43,43),(0x97b1308593e60ba721f94,43,47),(0x2ad63d62293a6cbc0906af,43,50),(0x44d27ec200c4b2f2084892,46,48),(0x181aee88b9b19e019b8b290,55,56),(0x1c8fd2b7c63d8abb7a0e222,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3235

namespace W113Vega13.C08.N3237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8e0126ecc333c5a0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x121d88195dbef3c80,0x121101010001,[.raw 2 0x375ddfd 30 0x323b19353234643232314b30052b062a04261420501d0a1802c519012d02]⟩,⟨2,0x2d2cadf4a14bbc3e0,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x14c1e09ea1351660,0x1021011000011,[.raw 2 0x1f75ff5 33 0x12e02283b5a382d3528322d30052c022b01a0224620021c12181216261002891b]⟩,⟨2,0x954f49edc9fa77a0,0x121011000011,[.raw 2 0x3775ff5 40 0x12f0201af3901af3802c535019634039032019631323003c22d042b092a0390243c20321804d81b]⟩,⟨2,0xea883717fea152f0,0x110110201110,[.raw 2 0x35d7f57 30 0x323b19381e361930012b19273222021f1e1e021c0a162c1001a019013a02]⟩,⟨2,0x36477c360744a5710,0x110101020001,[.raw 2 0x35ddffd 15 0x1932012b012a19070136020c020306]⟩,⟨2,0x2e659acc13979f10,0x110101021001,[.raw 2 0x35ddf7d 15 0x19371932012b012832090136020c04]⟩,⟨2,0x312b6f8ca5eb9e9b0,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x13a02323b19381e361930012b19273222021f1e1e021c0a162c1001a019]⟩,⟨2,0xcda66e2d9c0f6cb0,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a020b04012702]⟩,⟨2,0x1947c40e50efbce80,0x110010021111,[.raw 2 0x35f7f55 27 0x19381e3219300f2d012b0a230a1f161a0410020e1e0b3217013902]⟩,⟨2,0x7d960eed65c6fc30,0x110121000001,[.raw 2 0x35ddffd 12 0x1300224040136020c020306]⟩,⟨2,0x40770c8b9371c4f0,0x120100111100,[.raw 2 0x37df55f 33 0x283b5a382d3528322d30052c022b01a0224620021c12181216261002891b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3237.length) := [(0xdd26c32b4314ccd40,3,16),(0x12527ca147c03caf20,11,11),(0x119a33e1d760fbea20,11,16),(0x1990f2b007eb544030,11,59),(0x64e632cf56a28f92,13,43),(0x2d19a9e876af72400,14,14),(0xd3bab64c722d9ae0,14,31),(0x375b44e7cbf6a9a8,14,43),(0x36f229ca130710bd0,14,54),(0x25aedbb77cdd0ea30,14,55),(0x75936f0b944077a80,14,58),(0x1a93fa462581f85d0,15,50),(0x283551c1022793820,16,45),(0x319e6a6c538654d00,16,50),(0x680bffa133064e3b0,16,56),(0xd45aa3e63dd4070,17,43),(0x51321457a77e4000,17,51),(0xc18f0d1bf5cfc72b0,17,59),(0x2f03e2cb2ca73f82,18,43),(0x21016f4017b20e560,19,56),(0x12eec22626297bf2,22,43),(0x1dd41a747be4dd780,22,45),(0x783edfe6bca21db0,22,48),(0x2af60085202c7e9d0,24,45),(0x38b92c66389043600,24,50),(0x273b4808454763f80,24,54),(0x496ff09b8da8250,25,56),(0x53820980fb4a16c60,25,59),(0x935a6c6303c71ca,26,43),(0x1031f59ac64be7ca0,29,56),(0x44f3c9c7d985c7190,30,56),(0x2bb71779f02a11290,31,45),(0x6b748eb4db0a001f0,31,50),(0x8507cbe76c468d070,31,51),(0x75f5b94148aae37c0,31,53),(0x3258e5c035b1a90c0,31,54),(0x485f14ad8efafd230,31,56),(0x21e9ef7dc0b06920,31,58),(0xf4d8aa1dcc27154,32,43),(0xb8c1362d77c6eb70,32,50),(0x512021589e7b88e00,33,56),(0xc55257b3f3f40ad50,34,45),(0x111c810ee3cd6f1ee,35,43),(0x642cb56f678f964e0,35,49),(0x217c9842d0bae27210,35,59),(0x2131e39f615277b80,36,49),(0x4607168bcf6c89000,36,51),(0x2ca770306b1515000,36,53),(0xe8e10b8279cede6e8,39,48),(0x15de62cbaae8e5938,42,50),(0x6236a012752509e8,42,58),(0x11d2a46e013a3200,43,47),(0x4a69f2062faeb7e0,43,48),(0xae03ff49ad34ed17,43,50),(0x8c0759ad8f4e4c63,43,53),(0x5d1acccbee53f198,43,58),(0x4e7cf2da59e1af108,45,56),(0xc3ea3e387119c2cb8,46,48),(0x48322a3bc13cb71f0,46,56),(0x2660b92416f16e8b8,48,48),(0x8110d8718f7e7f870,48,49),(0x10ccb7890d4a71ab40,48,50),(0x16d8cb0fa7459c9a58,48,55),(0x1fd263d2ab28482c8,48,58),(0x4bfa99f6e45e8b8c0,49,54),(0xbd5e823b10e42fd90,49,58),(0xafbf1140be8a7a5a8,50,50),(0x95d1b2431f978e4b8,50,52),(0x7a7d7480a9114c200,50,55),(0x32ea9ff1e33945a58,50,56),(0x181192aea151d50f90,50,59),(0xcafd32db22bba000,51,51),(0x2c2f8df9663bd8958,51,54),(0x9b09b488efb342740,51,59),(0x4fa22b4f8f21f0678,54,54),(0x7c8ee628ae2845010,54,59),(0x4d398de855b49a540,55,58),(0x15b2855a6389d9a0,56,56),(0xab4424bdd48566a40,57,58)]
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
theorem conclusion : AffineWireTree.Solves t3237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3237

namespace W113Vega13.C08.N3238
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3238.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc0a698e,0x110101020001,[.raw 2 0x35ddffd 15 0x1932012b012a19070136020c020306]⟩,⟨2,0x57bd7c5,0x110101021001,[.raw 2 0x35ddf7d 15 0x19371932012b012832090136020c04]⟩,⟨2,0x58112bd,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x5a92390,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x5403ca6,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x9845ab3,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x13a0219381e361930322c012b19273222161f0a1e021c0a162c1001a019]⟩,⟨2,0x6905659,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x284630,0x110121001001,[.raw 2 0x35ddf7d 12 0x13002240203060136020c04]⟩,⟨2,0x253589f,0x110110201110,[.raw 2 0x35d7f57 30 0x19381e361930322c012b19273222161f0a1e021c0a162c1001a019013a02]⟩,⟨2,0x18d71b2,0x110010021111,[.raw 2 0x35f7f55 27 0x19381e3219300f2d012b0a230a1f161a0410020e1e0b3217013902]⟩,⟨2,0x44c8214,0x1000100111102,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x13fd218,0x120101001111,[.raw 2 0x37ddf55 16 0x13702013b0136013401320130020c0c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3238.length) := [(0x6d8b2,0,0),(0xdb568,0,1),(0xdb446,0,2),(0xdb0f2,0,3),(0xdaefc,0,4),(0xdb2c9,0,5),(0xdb206,0,6),(0xdb37b,0,7),(0xdb207,0,8),(0xdb27b,0,9),(0xdb38b,0,10),(0xdb1bf,0,11),(0xdb1e0,0,12),(0x6d864,1,1),(0xdb18a,1,2),(0xdb1d8,1,3),(0xdb5e7,1,4),(0xdb166,1,5),(0xdb228,1,6),(0xdb11f,1,7),(0xdb1e9,1,8),(0xdb1ec,1,9),(0xdb105,1,10),(0xdb237,1,11),(0xdb26d,1,12),(0x476f4a0,1,36),(0x2c081341,1,56),(0x6d7d8,2,2),(0xdb2d6,2,3),(0xdb571,2,4),(0xdb276,2,5),(0xdb07c,2,6),(0xdb2df,2,7),(0xdb127,2,8),(0xdb0ce,2,9),(0xdb2d7,2,10),(0xdb023,2,11),(0xdafcd,2,12),(0x6d992,3,3),(0xdb17b,3,4),(0xdb286,3,5),(0xdb388,3,6),(0xdb22f,3,7),(0xdb355,3,8),(0xdb33c,3,9),(0xdb23b,3,10),(0xdb3d1,3,11),(0xdb3b3,3,12),(0x6d631,4,4),(0xdb332,4,5),(0xdb33c,4,6),(0xdb3ae,4,7),(0xdb2df,4,8),(0xdb38e,4,9),(0xdb40e,4,10),(0xdb322,4,11),(0xdb334,4,12),(0x6d8fa,5,5),(0xdb319,5,6),(0xdb1a3,5,7),(0xdb2cc,5,8),(0xdb2d8,5,9),(0xdb1b9,5,10),(0xdb36f,5,11),(0xdb368,5,12),(0x6d88e,6,6),(0xdb359,6,7),(0xdb1f8,6,8),(0xdb14c,6,9),(0xdb353,6,10),(0xdb0cd,6,11),(0xdb07c,6,12),(0x6d892,7,7),(0xdb2da,7,8),(0xdb2ef,7,9),(0xdb12a,7,10),(0xdb3b4,7,11),(0xdb400,7,12),(0x6d937,8,8),(0xdb208,8,9),(0xdb2c3,8,10),(0xdb1d5,8,11),(0xdb195,8,12),(0x6d8bd,9,9),(0xdb316,9,10),(0xdb12e,9,11),(0xdb0f2,9,12),(0x6d85f,10,10),(0xdb39c,10,11),(0xdb3f6,10,12),(0x6d81b,11,11),(0x4b726a4a,11,12),(0x193bc179,11,36),(0x11ba5535,11,49),(0x6d7dc,12,12),(0x49181291,12,31),(0x1cbbd00,14,19),(0x1889c65,14,43),(0x1992d8ab,14,51),(0xcb6a6a,14,52),(0x4ae072,16,24),(0x9fc4f,16,31),(0x1ba4a4,16,43),(0x3ab0c3d,16,56),(0x1856fa1d,17,36),(0x675cc15,17,51),(0x640fb63,17,56),(0x4bdb6b,18,43),(0xa17c8b,19,43),(0x94feb3,19,51),(0x18d25f4,19,56),(0x6c3da5,22,43),(0xbaa755f,24,50),(0x221f084,24,59),(0xbaf452b,25,36),(0x2750a8,25,43),(0x1629d124,29,48),(0xf93f89c,30,56),(0x999d24d,31,46),(0x13bc7d0e,31,49),(0x14c5c94e,31,50),(0x87439c0,31,52),(0x20684acc,31,59),(0x23ee6323,34,50),(0x4a7ae9c4,35,36),(0x13bbf36,35,43),(0xe2db27c,35,56),(0xf3262c59,36,50),(0xa8c4fae,36,51),(0x4e820c49,36,54),(0xfc5c49b,36,56),(0x17c35c6f,36,58),(0x83a38c47,36,59),(0xe6203,40,43),(0x26e8b,42,43),(0x289cbb,43,43),(0x3ddf5d0,43,46),(0xce252,43,48),(0xf9093d,43,55),(0x56c1888,44,56),(0x17ff54ab,45,56),(0x18e6f777,46,48),(0x306e5d69,48,48),(0x95ab7140,48,50),(0x9af5389,48,54),(0x7b924c90,48,55),(0x12611d93,48,57),(0x2b3f9551,48,58),(0x6bedd201,48,59),(0x14ee2330,49,54),(0x83ab8484,49,59),(0x59704af5,50,52),(0x26998ca0,50,54),(0x41c22905,50,55),(0x40f5d20c,50,56),(0xe0029f,51,51),(0xa780c44,51,54),(0x18e03ac8,51,55),(0x1560cddb,51,57),(0x81ec06c,51,58),(0x3a86fcbf,52,59),(0x3d9c41fe,55,56),(0x12aced64,55,57),(0x240d23f7,56,59),(0x16642284,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3f5814a,![1,1,-3,2,0,0,-4,1,0,-1,1,4,3]),(0x853fc,![14,-12,28,-14,4,-17,27,-26,12,19,-26,35,40]),(0x811c482,![1,0,-1,-1,-2,1,1,-4,0,-1,3,-2,2]),(0x413a103,![0,4,-2,-2,1,0,2,1,0,-1,-2,0,0])]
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
theorem conclusion : AffineWireTree.Solves t3238 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3238

namespace W113Vega13.C08.N3242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x22f0ff2a38e545073ba3e8900,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1bd54db430d6594c4896e8700,0x110120001110,[.raw 2 0x35dff57 23 0x13b0219381930022b012a01260a201e190a18320c6413]⟩,⟨2,0x108ee1d722fe6f3dadaf34fc0,0x120101010001,[.raw 2 0x37dddfd 26 0x1932012b012a19070539053605350a30142d021d061402111911]⟩,⟨2,0xd964586847e3f4c4a66c89c0,0x1001021110001,[.raw 2 0x1f7d5fd 23 0x19381930022b012a01260a201e190a18320c6413013b02]⟩,⟨2,0xa37e25133094844ae452f1c0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x7e6f359d74fcd7ce08e91700,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12e021e3b053519321931012b6e221820021d0a11020f5a15]⟩,⟨2,0x2c26acd2a72d9ae48bb4d00,0x10110001102,[.raw 2 0x3dd7f5f 29 0x13a022d3914361432052d012b01b42338130211120e020d1e0c01b917]⟩,⟨2,0x6eb03a647636d193a67ee700,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,0xf7e8e2949b70b6d18cc3db00,0x120100111100,[.raw 2 0x37df55f 25 0x1e3b053519321931012b6e221820021d0a11020f5a15012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3242.length) := [(0x716cb3aa62e66e4f460ebd00,11,17),(0x1933925466ae842badd76edc0,11,57),(0xa0e5a835b881984cb2bd5a480,11,59),(0x7c2430cc8852c3835c41c640,12,55),(0x157c0ca2eea2788a0d0f960a,13,43),(0x3c81f2e5821d0ba9436fc0380,14,36),(0x667545950468963a376cc3a40,14,49),(0x5fe0645aec9fa224db0c1b00,14,54),(0x2efc2f663ca68639c635616c0,14,55),(0x5da81e572ac9886b2e7eab80,16,36),(0x10944856b59030598cfedb8a,16,43),(0x4a617058bb94f14bbafd40780,16,59),(0x7260ceeb9cf64efff57e0080,17,17),(0x694b54f599ddfe139d5ac1400,17,36),(0xca5f19c5405bc0f47a30bcc0,17,54),(0x13a4b0a064823eb56db4af7c0,17,57),(0xdf59ae21cea79bee3350d880,17,59),(0xcc3255083c39fdeb30c1e440,18,54),(0xf4340123edcbc2bea3ba280,18,59),(0x246bcb1fc7191f49bd4db1200,19,57),(0x1df28b595e249abc028821bc0,19,59),(0x5920a2aa4dd980160997be80,20,35),(0x27d9c9f5114ab2345426a9380,21,45),(0x16ccf135cd5151ef16a3ba80,21,49),(0x35be5d533be115392d5f81500,21,54),(0xab90904411b68b18f31f7780,24,35),(0x114cd9d48b47cd5626db62980,24,56),(0x18548e1a4b90aec66e957b740,24,57),(0x1a116004766051ec382383f40,24,59),(0x55fa3dd21baa2a087b41e0a,25,43),(0xc5166cf39dd0e28aa0ac900,25,53),(0x51a00b15fc97d2417da1300,25,54),(0x2671a784bc3d773d52de9a58,26,43),(0x22b7bae9e8ead6910a3c26d80,29,35),(0x5508c9018f8fdee061e7b1080,29,36),(0x14d3a2a1c072189c343394400,29,48),(0x28649f37260276469eb43b6,30,43),(0x151f1d8d3837f11171a667200,30,50),(0x176bf786455a1feac897c2b40,31,50),(0x8b82c309eaf4f9d118915200,32,35),(0x3112bebe5dce1a66c906386c,32,43),(0xf2386714fb356ad2e9ef6d80,34,34),(0x1a99aa06e1872deef39f1eb40,34,44),(0x154cf2fc28e6a020871e7e36c0,34,59),(0x22f2f3eeb33d5e629f8857f40,35,54),(0xc008d074901bbb1a853f8ddc0,36,53),(0x60e3ac65d90254c1f3747e580,36,59),(0x77c01fe6302368df1db47c0,38,54),(0x2ca87d7a6ecc9e56d12ca500,39,48),(0x412c126b364d5fb2db5cff,40,43),(0x32b837217425c88d7a23a7d,41,43),(0x3a36b45bb7603e2297d21000,42,45),(0x40aa28ce81449de8309edfa0,42,50),(0x243591667376ab70623bc83,43,43),(0x1d017671ac484ecfd96ab0ab,43,44),(0x2a4901075009e49311417e32,43,45),(0x3cbe8717363c3de9fc1f9467,43,50),(0xebf587fd4b8568a4b6fcdc7,43,57),(0xbef190b06dcc6783b635cb40,45,49),(0x5f6ee45d0387b02884cf26760,45,53),(0x2de31d78fdb2d17740860ae80,45,58),(0x3a6191305a00d4dac5e61f900,46,54),(0x148a03d8c6caf31685072d1c0,46,56),(0x2102d3e28288ca8f564c67480,48,50),(0x15c29027b39ef48283a92b1c0,48,52),(0x2ee8c24ec2feda69983ec5440,48,54),(0x5abbc6b12a0b86abae718c580,48,55),(0x3d9b16dcd4292ea748e629bc0,48,56),(0x8a142a90f1fac588633f84a80,48,57),(0x1fe766bea646af65fb265dc00,48,58),(0x38e1c16c54cf5ee4a9955b920,49,55),(0x846ce6b7503192c42334dbd20,49,58),(0x381643d2a204e5d3a9a54ac40,50,54),(0x5dd7d72c31082223b89746fc0,50,55),(0x3c0d462b92e074bf69c2b5f20,50,56),(0x75b8c19398d7a6604ba526160,50,58),(0x3169caac21583484bb44af340,52,56),(0xc69eeeb09e0834216c183900,54,56),(0x344f40d6632c8c039943d12e0,56,56),(0x32d090ad530df991e1872120,56,57),(0x4036ddfd3c1fa6b33f58644c0,57,57),(0x8b3b51278fbdefefb0bc120,58,58),(0x45085386452f645dda4a9100,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3242

namespace W113Vega13.C08.N3243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd50417b,0x110101020001,[.raw 2 0x35ddffd 31 0x1932012b012a19076e396e36552d02260a21141a0a1922180a140a1001f515]⟩,⟨2,0x3cf3be0,0x121101010001,[.raw 2 0x375ddfd 31 0x7d3a7d354b3401c83201c8300d2b0d2a02280d2602981d3211078417012d02]⟩,⟨2,0x87d6272,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13b02053a143719361430192c012b0f27041e021d02161e104b17]⟩,⟨2,0x22b0ccb,0x1101001210001,[.raw 2 0x177ddfd 8 0x13b020b04012702]⟩,⟨2,0x4e3575,0x110110201110,[.raw 2 0x35d7f57 27 0x53a143719361430192c012b0f27041e021d02161e104b17013b02]⟩,⟨2,0x10f72a6,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013b020b04]⟩,⟨2,0x748f4e8,0x110110001112,[.raw 2 0x35d7f57 10 0x13a020b020106013b02]⟩,⟨2,0x45bd89e,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x494c663,0x1000100111102,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x90b4e1e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x5305346,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12e0201320222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3243.length) := [(0x2c97f,0,0),(0x593f5,0,1),(0x5940d,0,2),(0x592a8,0,3),(0x591c8,0,4),(0x592be,0,5),(0x59163,0,6),(0x593f2,0,7),(0x59101,0,8),(0x59137,0,9),(0x59387,0,10),(0x59483,0,11),(0x5924a,0,12),(0x2cb08,1,1),(0x594ce,1,2),(0x58fe9,1,3),(0x591cd,1,4),(0x59187,1,5),(0x5914e,1,6),(0x5929f,1,7),(0x59048,1,8),(0x58e86,1,9),(0x59724,1,10),(0x595b0,1,11),(0x59095,1,12),(0x1186e566,1,14),(0x7e13ca3,1,48),(0x2c90a,2,2),(0x592dc,2,3),(0x5940c,2,4),(0x59244,2,5),(0x59040,2,6),(0x5946b,2,7),(0x59125,2,8),(0x58fb0,2,9),(0x59210,2,10),(0x598d2,2,11),(0x59125,2,12),(0x2cbc1,3,3),(0x59383,3,4),(0x59152,3,5),(0x592a5,3,6),(0x593b3,3,7),(0x59388,3,8),(0x59515,3,9),(0x58e15,3,10),(0x5910d,3,11),(0x59379,3,12),(0x2c841,4,4),(0x59305,4,5),(0x5930f,4,6),(0x5932b,4,7),(0x59249,4,8),(0x59381,4,9),(0x59321,4,10),(0x59047,4,11),(0x59319,4,12),(0x2c8c2,5,5),(0x5950f,5,6),(0x59135,5,7),(0x5934a,5,8),(0x59473,5,9),(0x59205,5,10),(0x58f51,5,11),(0x59367,5,12),(0x2c8d1,6,6),(0x59169,6,7),(0x59414,6,8),(0x592f2,6,9),(0x5928a,6,10),(0x591d8,6,11),(0x592c5,6,12),(0x2c96f,7,7),(0x591be,7,8),(0x59165,7,9),(0x592c5,7,10),(0x593b1,7,11),(0x591ca,7,12),(0x2ca39,8,8),(0x59550,8,9),(0x5911e,8,10),(0x58ecb,8,11),(0x593b1,8,12),(0x2caef,9,9),(0x58f4c,9,10),(0x58edf,9,11),(0x593d8,9,12),(0x2ca8e,10,10),(0x597e8,10,11),(0x59189,10,12),(0x2ca3d,11,11),(0x5908f,11,12),(0xc173bf95,11,36),(0x3b688700,11,45),(0x759aa8f1,11,50),(0xee210a2,11,58),(0x2c962,12,12),(0x8243548d,12,36),(0x18c7f20f,12,55),(0x6b429844,12,57),(0x35e5c626,12,58),(0x8e795b,13,43),(0x376182d,14,29),(0x9334100,14,36),(0x25099b,14,43),(0x330f730,14,47),(0x1ddafb27,14,49),(0x3ad14e7,14,54),(0x2cd782a,14,55),(0x341d2fb,14,58),(0x1e440230,17,36),(0x65a8eee,17,54),(0x18ed071e,17,57),(0xf84ec,19,43),(0x1277a5fd,19,50),(0x11c609e,20,54),(0x2d7b1b,21,43),(0xab79b5,22,43),(0x164da50b,24,54),(0x41cc071,24,57),(0x3715061,24,58),(0xb690ad,25,43),(0xdb78e72,27,54),(0xa6f66f,29,43),(0x42924c6,29,45),(0x2ca89ed,29,48),(0x144fc0c1,29,50),(0xe740a1a,34,50),(0x40085a9,35,43),(0x452dfc42,35,49),(0x6e85fe8c,36,49),(0x11d47e1fe,36,50),(0xb5853ffb,36,53),(0x6518e01e,36,54),(0x8ccda3,42,49),(0x6302af,43,46),(0x4cade0,43,55),(0xc300a5,43,56),(0x7d40da,43,57),(0x104b501,43,59),(0xaad5243,44,50),(0x126d803,45,49),(0x1e34cfdb,45,58),(0x8b4c0d3,46,54),(0x24f96a16,48,49),(0x5ba90db9,48,50),(0x74d29d7,48,55),(0x33d4d10d,48,57),(0x6cae9fdb,48,59),(0xbad6c2,49,54),(0xbeb79ed,49,55),(0x2c6fe48d,49,58),(0x3a88f534,50,54),(0x446d1409,50,55),(0x6e2eece,50,57),(0x7ef28519,50,58),(0xf99bba7,51,54),(0x7b38999,51,57),(0x18ef9ce4,54,55),(0x28107308,54,57),(0x1b81bfbc,57,57),(0x22c5859d,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x171ae2,![3,-22,7,40,2,-5,-12,15,-4,14,-24,8,-1]),(0xf0fc67,![1,3,4,1,0,-1,-3,1,-2,-4,2,4,-2]),(0x7a9f0,![13,26,36,10,-4,-14,-28,13,-22,-37,24,40,-17]),(0x71a8a,![11,-12,-15,-14,-15,-20,27,17,-40,34,17,14,-26]),(0xbcb72,![4,-18,40,9,1,-5,-3,-4,-1,-3,-4,4,0]),(0x247d1,![8,-3,0,-1,-19,19,-29,6,-19,-28,40,1,-24]),(0x892e4,![11,5,17,-40,-19,-23,38,-5,-15,7,27,-40,0]),(0xae289,![5,-8,40,17,-5,-10,-15,-7,-6,-9,16,-12,-5]),(0x71836,![9,18,3,-40,-12,-5,11,1,-20,-13,33,11,-11])]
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
theorem conclusion : AffineWireTree.Solves t3243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3243

namespace W113Vega13.C08.N3245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa11dfd90e8e798f7bb8b78,0x110101020001,[.raw 2 0x35ddffd 33 0x1932012b012a1907193a69396936692d01260a210a1e1e1a34180a140a0d029d17]⟩,⟨2,0xc3b67bf4dc128ca201efd8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x165741eabf3f89e9468fc8,0x1021010000111,[.raw 2 0x1f77fd5 34 0x13102193b193a4b3802a232192d0229322701c82256201a1c1a191413101003ae1b]⟩,⟨2,0x11632036bd3872302c94518,0x120101010001,[.raw 2 0x37dddfd 32 0x1932012b012a1907053a05390a3605350a320a30142d06160a140211020e2d17]⟩,⟨2,0x907a857daa1c4d27a3d920,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xf7bd0e17ed6e0bdee72f90,0x110021000011,[.raw 2 0x35fdff5 26 0x13b02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x3fd50dddac96e15e135500,0x110021000111,[.raw 2 0x35fdfd5 19 0x13b0202040f3b053a0a340532081802140f0d]⟩,⟨2,0xc0b2f0af40995cde0f630,0x120101111000,[.raw 2 0x37dd57f 34 0x193b193a4b3802a232192d0229322701c82256201a1c1a191413101003ae1b013102]⟩,⟨2,0x4a9d0ae840ac5c6466c8c0,0x1121001010001,[.raw 2 0x177ddfd 21 0x193a1935323219311930012b012a320c3211012702]⟩,⟨2,0x3f23dd1ad84d450960a878,0x1021100111100,[.raw 2 0x1f5f55f 19 0x53a0a3405320f310620021802140f0f013b02]⟩,⟨2,0x1bfcbc4f7f928075bfb568,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13402013b020204]⟩,⟨2,0x7b51182faaad39ce8fd2d8,0x120001011001,[.raw 2 0x37fdd7d 40 0x13b013501320601af3a01af3602c53201c8314b2d0d2b1b2a012901c8240a20461801fa1405d519]⟩,⟨2,0x12114bfad2ef16f9e3fdeb0,0x120011000011,[.raw 2 0x37f5ff5 19 0x13b02053a0a3405320f310620021802140f0f]⟩,⟨2,0x226267bb8ebaa7413cb110,0x1001010120101,[.raw 2 0x1f777dd 23 0xd2b072a012602ac230a1a78183c0e02c50f0132020104]⟩,⟨2,0x1a96f68815539d45652130,0x1010121101,[.raw 2 0x3f7775d 37 0xf382d3632352830052c022b05271e2202200e1f061e0e1832035a1b013a01320131022408]⟩,⟨2,0x47634e40dd80e2a810c0c0,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013a01350130022408]⟩,⟨2,0x679203b003c765cc5f0b18,0x1020010101110,[.raw 2 0x1ff7757 27 0x12d024b3532340196324b30052b062a0426501d141b0a1802c515]⟩,⟨2,0x1c669ad32727d77c81fe78,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1926357eb66e89d7099d58,0x20110101110,[.raw 2 0x3fd7757 21 0x12702193a1935323219311930012b012a320c3211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3245.length) := [(0x244b3566259bcd2cf892d6,13,43),(0xd62c11daa9d9b06993b908,13,55),(0xb6f56ded8ce409581655a0,14,14),(0x3addb66c1d39bde64e3898,14,55),(0x10b4ca616c498cf56ffb48,14,57),(0x16fee0655b3e0a104c20c0,15,43),(0xe445b4fa6312a3c93cf638,15,55),(0x3361c88e58abe42827e0f0,16,16),(0xc869f6f4698aced2d4b710,16,45),(0xe12ce6a71d031df308e850,16,55),(0x32e1cf88aa1671e4848e50,17,17),(0x2b4c272ef02561458e644e,17,43),(0x28b1150cd087b47af472048,17,58),(0x588698b25ef254f7f45d90,18,44),(0xcd58467f59b21a0f76ea50,18,58),(0x5484635aaea4d26fa26940,19,51),(0x9d920220c0f754e0deab8,19,57),(0xedc51e776619b0ae9de658,19,58),(0x475cad644b9ee69db2e610,20,20),(0x12b282f3e4e769864ab8500,20,24),(0x3453e7d0097da66188b930,20,54),(0x121b578ad47c2c6735ae168,21,49),(0xce26da74c04123fba3b028,22,49),(0x173541d420fb3820deaec8,22,56),(0x100e8eac7bb5b74c8c764b0,23,34),(0x141973f1c4223b9a27d950,24,24),(0xb8064ff8605c8a388aee0,24,25),(0x37efebae1a9e0fdc65eb0,24,43),(0x2944781d33426e65786a58,24,52),(0x607f59462db48546213680,25,29),(0x7fafd9175f2da21d506d08,25,52),(0x1d20cefd5084d6fbc6f2a8,25,54),(0x1bfc6032508e5d51c26fe0,25,57),(0x13b7f9466dade204d084c0,27,45),(0xcfa72d96441e55908c6670,27,46),(0x151443f5df1785cc24169e8,27,50),(0xd0b39f5e395a55cb7352d0,28,48),(0x96df13845ceb4c910f3c08,28,56),(0x23604e3e622b0d25c48a400,28,59),(0x29275c8a4869dcf86c890,29,30),(0x62e4832fb617bc2161d1e0,29,31),(0x2c7dd57a1a092af7b705bd0,29,50),(0x3e3bcdeaee1a55ed5d38e,30,43),(0x1148c28bb8cbb7533a42b0,30,52),(0x244f6560e4d59bea4e1292,31,43),(0x10d567c9ff46fc2ac67b930,31,45),(0x2561bdc0df1e472e2cf5bf0,31,58),(0x1c2e8bc7ca6bb122b8e78,32,48),(0x186d885fe1a920c94dc1360,32,55),(0x123baf2e24aee4f91e86290,33,55),(0x2bac6cbe62977cd0a9fe30,33,59),(0x71a658e914ab5cd03471e0,36,38),(0x24c6e9012b805c6f252bd0,36,41),(0x3ec19508a61373486481,38,43),(0x13902353053f234c2e5450,38,52),(0x1a3b96902a1247f07a1944,38,55),(0x304a07b598a452cf9bdd4,40,44),(0x366f2bf2536ab19b9d4e7c,40,53),(0x1d08832a5742d7c2ebd104,42,49),(0x2aa1be633f58bdc064e444,42,50),(0x26ec51b1af48e7df717c14,42,53),(0x37c849e2a77572802f4978,42,54),(0x4e1ea66ba3189e92abbf24,42,55),(0x341cfe44c09dae86cae050,42,58),(0x389919131421706a1de56c,42,59),(0x2de4b089e384b7bad6b64,43,43),(0xeaa4242314b65cbc33be8,43,44),(0x366cb3d77f8a788b588004,43,54),(0x30281bee3fa90560484e90,43,57),(0xa1917b9e9af74073df541,43,58),(0x1719c27121002e91b898a0,46,54),(0xe94324728a61143c3c7f8,53,56),(0x202af027733995e1e00140c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3245

namespace W113Vega13.C08.N3246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,54534,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x3abf9,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02012f02]⟩,⟨2,53021,0x110101020001,[.raw 2 0x35ddffd 33 0x1932012b012a1907193a69396936692d01260a210a1e1e1a34180a140a0d029d17]⟩,⟨2,0x23280,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,20084,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2c426,0x1101001210001,[.raw 2 0x177ddfd 12 0x13a01350130022408012702]⟩,⟨2,0x35603,0x120101010001,[.raw 2 0x37dddfd 32 0x1932012b012a1907053a05390a3605350a320a30142d06160a140211020e2d17]⟩,⟨2,55602,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013b02]⟩,⟨2,30440,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013a01350130022408]⟩,⟨2,1774,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3246.length) := [(13880,0,0),(28743,0,1),(28789,0,2),(29114,0,3),(28054,0,4),(28880,0,5),(28736,0,6),(28670,0,7),(28800,0,8),(28803,0,9),(28636,0,10),(28639,0,11),(28856,0,12),(60977,0,43),(14285,1,1),(28408,1,2),(28473,1,3),(28683,1,4),(28563,1,5),(28479,1,6),(28555,1,7),(28553,1,8),(28604,1,9),(28593,1,10),(28562,1,11),(28503,1,12),(14396,2,2),(28235,2,3),(28615,2,4),(28413,2,5),(28835,2,6),(28535,2,7),(28476,2,8),(28479,2,9),(28585,2,10),(28552,2,11),(28537,2,12),(14017,3,3),(28628,3,4),(28362,3,5),(28592,3,6),(28788,3,7),(28445,3,8),(28420,3,9),(28614,3,10),(28869,3,11),(28318,3,12),(13905,4,4),(28762,4,5),(28958,4,6),(28898,4,7),(28775,4,8),(28710,4,9),(28780,4,10),(28893,4,11),(28660,4,12),(14245,5,5),(28520,5,6),(28510,5,7),(28529,5,8),(28542,5,9),(28598,5,10),(28477,5,11),(28428,5,12),(14333,6,6),(28202,6,7),(28529,6,8),(28550,6,9),(28460,6,10),(28205,6,11),(28604,6,12),(14287,7,7),(28478,7,8),(28469,7,9),(28406,7,10),(28651,7,11),(28658,7,12),(14276,8,8),(28536,8,9),(28567,8,10),(28420,8,11),(28468,8,12),(14278,9,9),(28610,9,10),(28425,9,11),(28483,9,12),(14274,10,10),(28321,10,11),(28556,10,12),(14404,11,11),(28713,11,12),(79940,11,43),(0x21a1d5,11,56),(0x9ffdb,11,57),(0x172946,11,58),(14243,12,12),(0x202fe6,12,55),(22947,13,43),(13294,14,43),(0x1c757,14,53),(0xfc490,15,36),(1875,16,43),(44021,17,17),(0x2c2ee,17,57),(21823,18,43),(7905,19,43),(6576,19,50),(0x19fb1,19,56),(90595,19,58),(0x186f5,24,55),(0x39f1e,24,56),(6887,25,43),(0x537c7,27,58),(0x9994c,28,36),(0x355eb,29,50),(9498,29,56),(14006,31,34),(7945,31,43),(77275,32,36),(0xed19a,34,45),(45140,34,48),(0x123715,34,50),(46801,34,51),(0x128f6d,34,54),(0x8aa2e,34,58),(0x8007e,35,36),(13225,35,43),(0x18172c,35,57),(4170,36,38),(0x548f6,36,44),(0xe3d6f,36,48),(0x4ec63c,36,50),(0xa3cf0,36,53),(0x2b524c,36,54),(0x2c757b,36,57),(0x2e5401,36,58),(4396,42,58),(195,43,43),(83253,43,48),(16513,43,57),(0x70350,44,50),(0x7818f,45,46),(0x4d1cb,45,47),(0x156429,45,48),(0x3ce90,45,49),(0x7e348,46,46),(0x23e25,46,48),(0xa61d2,46,54),(0x8fbc5,47,48),(0x5d810,47,58),(0x19da3a,48,48),(0x163b87,48,50),(0xcec9a,48,55),(0x51c5f,48,56),(0x27ce56,48,58),(0x20a85,49,58),(0xe7b23,50,52),(0x15f758,50,54),(0x17ebf5,50,57),(0x112168,52,54),(0xdcc29,52,56),(0x35d95,53,57),(0x1a849,54,54),(0x101a75,54,58),(0x66dcb,56,57),(0x7c920,56,58),(0x8f339,56,59),(0x16a2f0,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(723,![0,21,-40,0,-6,15,-19,-7,15,15,19,-23,-17]),(371,![0,5,-23,18,2,-4,-36,29,-9,-9,-11,40,6]),(69774,![2,1,0,1,-2,1,-1,-3,-3,-3,4,1,3]),(1093,![18,-4,-15,-40,-22,-7,21,17,-2,-2,14,21,-15])]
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
theorem conclusion : AffineWireTree.Solves t3246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3246

namespace W113Vega13.C08.N3249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x659b39c88d3c317f7597192,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13b02012c02]⟩,⟨2,0x6f75be305f9e948dd8970dc,0x1010010001112,[.raw 2 0x1df7f57 11 0x13b02192c012b012a1907]⟩,⟨2,0x413675dd5ac4ba13a9fd0fa,0x1020010001111,[.raw 2 0x1ff7f55 31 0x13b02323a5a390f32192e192c0326192501b4230e204c1d0a19101101d719]⟩,⟨2,0x2e3667e66a47d1c2d22821e,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x6261f08049eea4f4e25b83a,0x1001010120011,[.raw 2 0x1f777f5 46 0x1e3b233a0f39143605340531142f012b1219061304104117233b233914371e365f320530012b08211c110c0e6915]⟩,⟨2,0x5508018167ca8d42f466a9a,0x1101200111000,[.raw 2 0x177f57f 10 0x13a0201390137013306]⟩,⟨2,0x95cd9cf7093fa2348ee2126,0x110101020001,[.raw 2 0x35ddffd 34 0x1932012b012a1907053b0a3a19360f330a320f2d081a021406110210020e14033219]⟩,⟨2,0x7eaa97e04d6a9046c5693c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3e450992b2128cf8c9c58cc,0x10211000111,[.raw 2 0x3df5fd5 10 0x1390137013306013a02]⟩,⟨2,0x1aa96cf4196446ecd8d5e22,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13901350132020c02010a012f02]⟩,⟨2,0x71c4ef6ac394daee0af606,0x111021000001,[.raw 2 0x357dffd 25 0x13002053605330532052d1e24041a0218021102100a011415]⟩,⟨2,0x222e44b863bfe9970569e46,0x1101021010011,[.raw 2 0x177ddf5 10 0x133020b040139020304]⟩,⟨2,0x70a2f3a47175b813f5ad30,0x110121001001,[.raw 2 0x35ddf7d 29 0xf3b233a283828324b30012b0f276e24181f0214021073170136020c04]⟩,⟨2,0x2d5b4cda4434abccf2c1604,0x121011000011,[.raw 2 0x3775ff5 14 0x12f02013901350132020c02010a]⟩,⟨2,0x45bb451d2b9d77f5d6b4eae,0x10120101100,[.raw 2 0x3ddf75f 10 0x1390203040133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3249.length) := [(0x2e1ec010bbcf4143d5cce04,1,14),(0xc3815d4378b76af0de3c,1,25),(0x877754e39532d426761e03a,1,42),(0x28e97bdaf9fe0128cabc4c6,13,54),(0x989c432b6e018f9857fb30,14,31),(0x2d904d3a34bd5adad6cda08,14,54),(0xd0aaf73a2a6171d0a653080,14,55),(0x7b7d904eceac095419c3270,16,31),(0x14592835e4028049b1fff26c,16,36),(0x136c94832143d6e0dfe777a,16,43),(0x22dcf850c065cc4c170fd04,16,51),(0xf9b890e5b28cf614b2e058,17,17),(0xfff234e723d9c4ba49828d2,17,50),(0x7ebbae15cf78387367ff7d6,17,58),(0x1859557ac69f5f1e110ea84,17,59),(0x5f322f0e35213d7811dc05a,18,50),(0x10fac58b25c7f272bf1c174,19,25),(0xfbe289da4aa1d87c4cdecf8,19,51),(0x654111733031a3344d56fb6,20,54),(0x1a9f3ad3d50ca7a16f34e60,24,35),(0xdf95b0b66ee7ddd4fb8a7e6,24,45),(0xd46e5bff7bc6dfbba55b0aa,24,54),(0x3070da0649f7da33507ac6c,24,56),(0x33385955a13d05227fae25a,24,58),(0x269464325932ced42c7c540,25,29),(0x8da3ce12723e8469ec5626,25,43),(0xbbf7b7135993e46e5bb3d2,25,51),(0xb377c3ee2138bd9354a00,25,59),(0x1c128b93fe716e94eab91ec2,26,51),(0xb4b65f6bf2f0e455da9e988,26,59),(0x12e69b4828df58c4126754c6,27,50),(0x1be8208d2943e4b98640c2,27,57),(0xb865c8ac0a522e6a9852a96,28,50),(0xa40c9667288241d7eecccac,28,57),(0x254f46d67c1494020419afc,29,29),(0xa1d1217d60ae41c40aab8d4,29,47),(0x5c4d484ac68e2a8087eafe2,29,50),(0x2b3be0b413d13ceb00bd1330,29,57),(0x63ed21662c994910b5c8a8,30,43),(0x1f2ef995a74f8c012cf5c34,30,51),(0x2075be6b570113a69633fdf2,31,45),(0x397115002b5a76b631ba196,31,48),(0x48401f1bffdf10456aee16c,31,51),(0x9d97ac43cf95a19fd4fe88,31,54),(0x4299e83afd88d7cd2008804,31,57),(0x4d1d208ea19371788e18382,33,54),(0x3927b5ddc55cd046445d4,38,56),(0x1f1b324ed098fd001ca21b90,39,57),(0x2dc56d135f4937e9d84af9,40,56),(0xc494d6e85131635fcd09d9,41,56),(0xb9d91fc7e19aa8e2e98bb,42,43),(0x1b60a0938a6507694ee86bc,42,54),(0x35f1c1577dd849d47039e2,42,56),(0x2159730ac93698e694f865,43,43),(0x810d9a3fe56e88bd836d52,43,45),(0x18557d1d1342987e778e9d1,43,46),(0x3304dd9938b919f8ad0c827,43,47),(0x2bbd62a051362816bd7338d,43,50),(0x1526dab05939529653265df,43,55),(0x94247b7e396db248b612dd,43,59),(0x18709e3159a9fa0c720ae5d6,44,50),(0x7499660e326e15bd7d2d7f8,46,47),(0x3bb60e18c9b9becb0c4beba0,46,55),(0x218217d0685c7048ced23e26,46,56),(0x2778083616c2e4aa01974b21,47,47),(0xd8b558510d619a5e18e87df,47,51),(0x2731ddd54afe5e2f87fcf2f,48,48),(0x8b6eabc5b781deb94702df3,48,56),(0x3276da974088889302d44c0,49,56),(0xa8eb9e659a80a72def849ae,50,52),(0x82b65ac71df9437c2a22ea5,50,53),(0x2f3aa6db12ddbf0fedf2dff8,50,55),(0x332e8e52db8e01bee5874d1,51,54),(0x13fa4a742b82d581a582dd5,55,57),(0x376a74ca121b07fecbb183a4,56,57),(0x1de57c4d7aac7a17ff1d0729,56,58),(0xfcaa995df26ee723178014d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3249

namespace W113Vega13.C08.N3250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5f32139,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x1208e954,0x110101020001,[.raw 2 0x35ddffd 32 0x1932012b012a1907053a0a36053305320a2d041a02180211020e0a030a011917]⟩,⟨2,0x49c5f7,0x110101021001,[.raw 2 0x35ddf7d 15 0x19371932012b012832090136020c04]⟩,⟨2,0x436361d,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,0x6e5c2f,0x121101010001,[.raw 2 0x375ddfd 36 0x1af3902933703c23402de3201af3104f130242b122a2126049c1d018c110fb717012d02]⟩,⟨2,0x53a5b95,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013b02]⟩,⟨2,0x4a7fc29,0x1101021010011,[.raw 2 0x177ddf5 10 0x133020b040139020304]⟩,⟨2,0x7920b62,0x1101200111000,[.raw 2 0x177f57f 10 0x13a0201390137013306]⟩,⟨2,0x1df5b62,0x1010010201111,[.raw 2 0x1df7f55 21 0xa3805370f2d012b02210416041508102311013b02]⟩,⟨2,0x1d84004,0x1001210110000,[.raw 2 0x1f775ff 10 0x13a0139013306013702]⟩,⟨2,0x688d6e8,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013b02]⟩,⟨2,0x2fb91c2,0x120100111100,[.raw 2 0x37df55f 31 0x193a0f39143714360f351e3214310530012b1e2212200a10140b4b1b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3250.length) := [(0x7b96c,0,0),(0xf7a6f,0,1),(0xf7a38,0,2),(0xf7979,0,3),(0xf72d9,0,4),(0xf79ac,0,5),(0xf7a28,0,6),(0xf7a06,0,7),(0xf7989,0,8),(0xf7a10,0,9),(0xf79c3,0,10),(0xf7a0e,0,11),(0xf7a52,0,12),(0x7bd82,1,1),(0xf7a35,1,2),(0xf76ed,1,3),(0xf7b47,1,4),(0xf7652,1,5),(0xf7baf,1,6),(0xf7753,1,7),(0xf793b,1,8),(0xf773f,1,9),(0xf7538,1,10),(0xf773f,1,11),(0xf7787,1,12),(0x4108012d,1,14),(0x201da5631,1,36),(0x255ebc6c,1,48),(0x5676fa7c,1,51),(0x272d69bb,1,54),(0x7ba43,2,2),(0xf77d5,2,3),(0xf7957,2,4),(0xf79ba,2,5),(0xf77b6,2,6),(0xf796a,2,7),(0xf77e8,2,8),(0xf7727,2,9),(0xf77fb,2,10),(0xf77d8,2,11),(0xf750a,2,12),(0x7bc10,3,3),(0xf7958,3,4),(0xf7855,3,5),(0xf774b,3,6),(0xf7721,3,7),(0xf77f8,3,8),(0xf7833,3,9),(0xf7922,3,10),(0xf7791,3,11),(0x419fe1a3,3,12),(0x97dddc3,3,36),(0x4203ff7a,3,45),(0x7b926,4,4),(0xf7a48,4,5),(0xf7a6b,4,6),(0xf79cd,4,7),(0xf79c2,4,8),(0xf7a28,4,9),(0xf7a46,4,10),(0xf7967,4,11),(0xf7973,4,12),(0x7bb6f,5,5),(0xf77ba,5,6),(0xf77a4,5,7),(0xf77fc,5,8),(0xf782b,5,9),(0xf77b1,5,10),(0xf7872,5,11),(0xf7983,5,12),(0x7bd4d,6,6),(0xf78fe,6,7),(0xf78ff,6,8),(0xf76f8,6,9),(0xf7587,6,10),(0xf77d2,6,11),(0xf7602,6,12),(0x7ba5e,7,7),(0xf7878,7,8),(0xf7897,7,9),(0xf7937,7,10),(0xf75be,7,11),(0xf78d6,7,12),(0x7bc39,8,8),(0xf779b,8,9),(0xf771b,8,10),(0xf7821,8,11),(0xf7746,8,12),(0x7bbe3,9,9),(0xf77d4,9,10),(0xf7858,9,11),(0xf77a6,9,12),(0x7bc16,10,10),(0xf7989,10,11),(0xf78eb,10,12),(0x7bb13,11,11),(0xf77fa,11,12),(0x67eb3e83,11,50),(0x2cb74c72,11,56),(0x7bb40,12,12),(0x6faef16,12,24),(0x283f4e,12,51),(0x21c9cd30,12,56),(0xc88e916,12,58),(0x27a284,13,43),(0xd53fc6,14,43),(0xe3a7f,14,51),(0x1d45265e,14,55),(0xcc96f7,16,43),(0xc9bf53,16,56),(0x378b598,17,50),(0x18e149d1,17,51),(0xe51621,17,58),(0x242fb5,18,43),(0xce7279,20,36),(0xc0db611,24,56),(0x1704eaea,26,36),(0x5e372c5,29,57),(0x20c41e93,31,35),(0x11f259fd,31,36),(0xf2889,31,43),(0x116af72d,31,45),(0x2f0f471,35,43),(0x1b62e2c6,35,49),(0x2414bd59,35,50),(0x121824b7,36,39),(0x81189ef4,36,45),(0x61422433,36,46),(0xab244e6,36,47),(0x12250f6a,36,49),(0xa0bdded8,36,50),(0x9e164aa,36,52),(0x11727712,36,55),(0x132e47,40,43),(0x26f909,43,43),(0x29ed25e,43,45),(0x33eef44,43,46),(0x28fe3b5,43,48),(0x30ac01b,43,55),(0x8cf9c322,45,49),(0x4719e071,45,55),(0x57d8a429,45,56),(0x181673e1,45,58),(0x924c7d5b,46,48),(0x6610615,46,49),(0x7cc962d,47,57),(0x3833de1d,48,50),(0x397e978a,48,55),(0xc5e434c,48,57),(0x19b98b65,50,50),(0x2b8e7967,50,53),(0x87b91446,50,55),(0x9845c10,50,56),(0x41169b0c,50,57),(0x4255d704,50,58),(0x1bcf7fcb,51,51),(0xed5ee1b,51,55),(0x1982e789,51,58),(0x3dfd202,54,55),(0xe10ef1b,54,56),(0x2140668,54,59),(0x182beff1,55,57),(0xe790da7,56,57),(0x146bc876,56,58),(0x2264f391,57,57),(0xf15828b,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x122be0,![4,10,-16,-14,-16,19,7,-40,4,8,33,-39,-12]),(0x5e562,![2,17,-40,4,-7,20,-13,27,-5,-8,0,9,-28]),(80415,![3,40,8,-10,6,-7,36,1,12,-6,-24,-6,-13])]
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
theorem conclusion : AffineWireTree.Solves t3250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3250

namespace W113Vega13.C08.N3252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x13809fc794112b65efed32,0x1010010001112,[.raw 2 0x1df7f57 13 0x13b020c04192c012b012a1907]⟩,⟨2,0x904d8893d9a4fd39f448fe,0x10010001112,[.raw 2 0x3df7f57 19 0x13b02032b022a012919250a13141214117d0f]⟩,⟨2,0x4b1c31e5ce9bf0a3d4baf2,0x10010002111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,0x115d97ab4a3e1a610de75a,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13b020c04012c02]⟩,⟨2,0x90162489395fa6e4fe6532,0x20010001111,[.raw 2 0x3ff7f55 38 0x13b0201e1393236029332323001e12e0729032602de2303c222018c1d01b41107840c04bf19]⟩,⟨2,0x19070d35c11c19f71f8596,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x2d3a472dd7c98319c1a92,0x1021011000011,[.raw 2 0x1f75ff5 31 0x12e02143b23391436373537320530012b28221020101d0a111a103c0b731b]⟩,⟨2,0x7f577515ce65c5344fbcd2,0x110101020001,[.raw 2 0x35ddffd 15 0x1932012b012a19070136020c020306]⟩,⟨2,0x2bd1c5de8c47ddd9e07f18,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x189d8ad4c3af58721dc146,0x111021000001,[.raw 2 0x357dffd 25 0x13002053605330532052d1e24041a0218021102100a011415]⟩,⟨2,0x58b24e8956ca3c9938dd92,0x120101010001,[.raw 2 0x37dddfd 13 0x1932012b012a1907012d020904]⟩,⟨2,0x532e4acc71593a1bdb1c22,0x1010012000111,[.raw 2 0x1df7fd5 8 0x13a020c04012c02]⟩,⟨2,0x2df395e38713276c1167b4,0x10012000111,[.raw 2 0x3df7fd5 8 0x13a02012c020c04]⟩,⟨2,0x14a0161ad74aa52ba770ec,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x69607479c1d44e740afb66,0x120100111100,[.raw 2 0x37df55f 31 0x143b23391436373537320530012b28221020101d0a111a103c0b731b012e02]⟩,⟨2,0x13d841196ff4a3dabeee4c,0x1001010120011,[.raw 2 0x1f777f5 35 0x133022204323b0f3a3c39193601b9320f310a2d022b1c2104183c1106101c0e01dc1b]⟩,⟨2,0x16044d398dbd8431221d60,0x121011000011,[.raw 2 0x3775ff5 14 0x12f02013901350132020c02010a]⟩,⟨2,0x3ac8cf143d876f0fc422ee,0x110121000001,[.raw 2 0x35ddffd 12 0x1300224040136020c020306]⟩,⟨2,0x3c050a8dad078f6664fbc6,0x1001021010011,[.raw 2 0x1f7ddf5 37 0x1330201b43b01c8390536193501dc3001d22c082b0a200a1f021b0818441101b01003b81b]⟩,⟨2,0x2e3a6a49f6162756ebefaa,0x1000100111102,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,0x62d2bdabf47909e0069c84,0x10120101100,[.raw 2 0x3ddf75f 27 0xf3b143905380532052c022002180214021202101e150133020b04]⟩,⟨2,0xd8c427591363ecd19939c,0x110100121100,[.raw 2 0x35df75f 31 0x143b23391436373537320530012b28221020101d0a111a103c0b731b013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3252.length) := [(0x30f1f70a9d7c4476430cc6,1,38),(0x4ae9eaa2d5ec4b048b541a,1,42),(0x6eaa72a9f5a978a5e71b28,11,43),(0x31bbee950d5537b15bf27c,13,51),(0x199a131fa020cd28d49274a,13,59),(0xbf3dbbb3d5db1a1f20d288,14,14),(0x6f5a5c89f880db72d87850,14,16),(0x14589a5e581d1012a3b4820,14,51),(0x3dff3d366f36a16a8b132c,15,16),(0x3a0ad7e4ead87d623ee460,16,16),(0x383f90d04a370ab84e29d4,16,17),(0x1031cfe0c86fc0c25c7d28,16,31),(0x138970f5369f7f4253001c,16,33),(0x25335b587f5163673bfd8,16,42),(0x1d1fb3d583b013f341aad8,16,43),(0x3f4bcb8ea7617f957346c,17,17),(0x2ff29dc30759ff397bd294,17,25),(0x169e926aa488b7e94cf9a,17,38),(0x1fce0209731990f8d0008e0,17,50),(0x69c84979a7ecd8667ad47e,17,54),(0x85e1e69e207ec2840901be,18,48),(0x13a9c1ae2868147eb5a306,18,50),(0x455779dc92b5760519ea04,19,25),(0xa4b26ef4b5dd092b43518,19,38),(0x196d731c56c337edba9e56,19,41),(0x45076ab8d542fdac5b8b8,19,42),(0xe3786f56362782de1aa028,20,57),(0x2a67ee354b6010bf4cb2a2,20,58),(0xa7985891ebba416283f62a,21,59),(0x277db760b266cc6a5c53f2,23,54),(0x391ab08bd75ef80d5b8850,24,24),(0x15cb192b55ce67cbabbe14,24,25),(0x373eede4b21db14240fb4,24,38),(0x266b0c65680103a69d68304,24,45),(0x1fd090f847ef6684fd30fe,24,54),(0x2197055e89315c9f9fdd0,25,27),(0x202c33575d47ca680815ce,25,43),(0x41b8d28dba6c518ac5efb0,25,53),(0x20ebc1c942681e2c8c6403c,27,50),(0xe1e3c3599a4bea80f934ac,27,54),(0x2057cc3e40210082824e00,27,58),(0x2de7b94bdb108d99fd55d4,28,57),(0x726db091609385a44a804,29,51),(0x520f1f9b78d014a9a12a34,29,58),(0x39a44f9552781c04245bbe,30,54),(0x2044d5bbea7179477d06eec,31,45),(0x2d20ec575a846f8cc055a,31,48),(0xe582d5586a69a7011f659a,31,49),(0x5d5e216bdf0ab0ac1f0fe2,31,54),(0x2f78365ca00c256af5e60c,31,57),(0x21e45f59e3894dd19222cbc,33,50),(0xfb16a84e4abb2a699dae98,33,57),(0x1d47351eb9b43a4ba8f25e,36,38),(0x2c2e62b5986e9e37dcc806,36,41),(0xb14c52fad17927df3fd61,38,52),(0x3468392e475bce31f5f9a5,40,48),(0x383d956757662c222260f4,40,50),(0x2df71e65ed384e2108e33,40,52),(0xac7750535b787c434b1df,40,59),(0xbade6dcc68281dfa7fe41,42,47),(0x16e98abf04543bd904e9c3,42,50),(0xed981e94f2cf946a4eee9,42,57),(0xba475f3c4bea8809c55cf,42,58),(0x1bb96bd03a9b5bf5d647b,43,43),(0xa4351b48f143339eb4255,43,45),(0x105d739f6e72099e83db0b,43,47),(0x2c5f818fb4f1780ff1991d,43,50),(0x4ced46ab6c234b324cd7c,43,51),(0xd04a4eadf3dc082dcf941,43,54),(0x2f6468e299ab8e42175d5,43,59)]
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
theorem conclusion : AffineWireTree.Solves t3252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3252

namespace W113Vega13.C08.N3253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,39135,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x22b8b,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013a02]⟩,⟨2,0x4807c,0x110101020001,[.raw 2 0x35ddffd 15 0x1932012b012a19070136020c020306]⟩,⟨2,84774,0x121101010001,[.raw 2 0x375ddfd 36 0x1af3902933703c23402de3201af3104f130242b122a2126049c1d018c110fb717012d02]⟩,⟨2,38184,0x1010012000111,[.raw 2 0x1df7fd5 8 0x13a020c04012c02]⟩,⟨2,88175,0x10012001111,[.raw 2 0x3df7f55 8 0x13a020304013b02]⟩,⟨2,85517,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13402013a020b04]⟩,⟨2,37474,0x1020100111100,[.raw 2 0x1fdf55f 21 0x13b0139023502320131012d022402010211012f02]⟩,⟨2,13862,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,0x1e67b,0x10010201111,[.raw 2 0x3df7f55 10 0x13a0222020306013b02]⟩,⟨2,2600,0x110101021100,[.raw 2 0x35ddf5f 10 0x1320202040133022204]⟩,⟨2,48485,0x10120101100,[.raw 2 0x3ddf75f 10 0x1390203040133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3253.length) := [(2055,0,0),(1260,0,1),(2016,0,2),(2535,0,3),(2987,0,4),(1878,0,5),(1487,0,6),(1579,0,7),(1126,0,8),(1460,0,9),(2176,0,10),(2447,0,11),(2647,0,12),(1409,1,1),(2266,1,2),(1711,1,3),(2125,1,4),(2228,1,5),(2541,1,6),(2637,1,7),(2850,1,8),(2534,1,9),(1984,1,10),(0x2adf65,1,11),(1559,1,12),(0x2c237a,1,36),(0x550b3,1,48),(957,2,2),(1855,2,3),(1558,2,4),(2573,2,5),(2066,2,6),(1611,2,7),(2436,2,8),(2513,2,9),(3077,2,10),(1725,2,11),(1876,2,12),(1328,3,3),(1227,3,4),(2630,3,5),(1911,3,6),(1452,3,7),(1855,3,8),(2298,3,9),(3164,3,10),(2474,3,11),(3021,3,12),(41352,3,43),(0x9892b,3,45),(1764,4,4),(2075,4,5),(2038,4,6),(1786,4,7),(2438,4,8),(2249,4,9),(1668,4,10),(865,4,11),(1128,4,12),(973,5,5),(2363,5,6),(2709,5,7),(1988,5,8),(2013,5,9),(1857,5,10),(2900,5,11),(2621,5,12),(1249,6,6),(2346,6,7),(2721,6,8),(2546,6,9),(2068,6,10),(1849,6,11),(1926,6,12),(901,7,7),(3001,7,8),(2863,7,9),(2717,7,10),(1122,7,11),(1470,7,12),(21159,7,43),(1409,8,8),(2425,8,9),(1439,8,10),(2003,8,11),(1666,8,12),(1119,9,9),(1637,9,10),(2458,9,11),(2197,9,12),(1128,10,10),(3596,10,11),(3068,10,12),(1124,11,11),(2915,11,12),(12104,11,43),(34035,11,45),(0x821eb,11,47),(0x11b42e,11,50),(0xc6083,11,56),(0xc775c,11,58),(1745,12,12),(9709,13,43),(0x7e534,14,50),(0x1b81a,14,58),(8276,16,43),(7784,16,56),(63147,17,25),(0x346d7,17,50),(0x1c0eb,17,54),(0x71b8a,18,50),(25038,24,35),(1612,24,43),(67590,24,45),(0x2261b,24,54),(0x3ca32,24,56),(3505,24,57),(6244,26,43),(50270,27,50),(9431,29,43),(0x26adb,29,48),(1163,29,56),(0x584e6,29,58),(10323,31,43),(0xc481b,31,45),(0x3eae9,31,50),(72520,31,58),(0x2a2591,34,36),(0x118c08,34,48),(0x38451,35,48),(0xf1d3e,35,51),(0x28bdfc,35,52),(45282,36,36),(0x4a62d,36,44),(0x15a0cd,36,45),(0x21342b,36,50),(0x61cf4,36,52),(8388,36,53),(0x141955,36,54),(0x14c8b6,36,55),(0xc61af,36,57),(479,43,43),(32624,43,47),(16178,43,51),(9751,43,52),(0x4e61b,44,54),(36793,45,49),(0x4d727,45,52),(0x70224,47,48),(0x82c94,48,50),(0x6ff7d,48,55),(0x15a873,48,58),(18974,49,56),(0x106e65,49,58),(0xf362c,50,50),(0x1ad1f6,50,52),(0x1176df,50,55),(0x15c887,50,57),(0x31a5d,51,55),(0x34650,52,56),(0x19fda,52,57),(0xe6ef4,54,55),(8889,55,58),(21317,56,59),(74180,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(738,![6,-3,-32,-21,-21,26,-7,-40,15,21,38,-38,-11]),(35133,![1,0,-3,2,-1,-1,-3,4,1,0,1,-1,-1]),(901,![31,-26,0,29,-23,5,-16,-21,-30,-12,26,30,40]),(854,![3,7,38,-19,-13,-16,-19,3,-15,-17,36,7,-40])]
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
theorem conclusion : AffineWireTree.Solves t3253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3253

namespace W113Vega13.C08.N3254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2afb2,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,68297,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,97541,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x25b64,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,40319,0x110101021011,[.raw 2 0x35ddf75 29 0x3732012b01210b1f011d011a01190b160b1301102d0137170137020204]⟩,⟨2,35278,0x1001010120001,[.raw 2 0x1f777fd 29 0x41370530022b012a061f021a02170816081202104b1501320202020106]⟩,⟨2,32929,0x1001010120011,[.raw 2 0x1f777f5 34 0x19637193664341931642f072b022a1e1a32190a13321001fa0102f7190132020204]⟩,⟨2,48798,0x110121001111,[.raw 2 0x35ddf55 20 0x12902260a214c1f0a1a0a160a1301a50f013702]⟩,⟨2,89833,0x1001010121110,[.raw 2 0x1f77757 30 0x53705360532052d041a02180211020e0a03140114151932012b012a1907]⟩,⟨2,78435,0x121101010001,[.raw 2 0x375ddfd 27 0x4b3532340196324b30052b062a0426501d141b0a1802c515012d02]⟩,⟨2,0x2b786,0x1001020111000,[.raw 2 0x1f7f57f 29 0x13702030419330c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3254.length) := [(2467,0,0),(6107,0,1),(7014,0,2),(6891,0,3),(5171,0,4),(6404,0,5),(4087,0,6),(6328,0,7),(4583,0,8),(4589,0,9),(6791,0,10),(4939,0,11),(5698,0,12),(77259,1,1),(5493,1,2),(5532,1,3),(6066,1,4),(5538,1,5),(5722,1,6),(5437,1,7),(5518,1,8),(5857,1,9),(5696,1,10),(5658,1,11),(5603,1,12),(0x5c9e6,1,17),(0x14e8eb,1,35),(0x478dc,1,45),(0x6ec06,1,53),(0x6d8a4,1,54),(98581,1,55),(2211,2,2),(4418,2,3),(6903,2,4),(4662,2,5),(7123,2,6),(4528,2,7),(6316,2,8),(6918,2,9),(4779,2,10),(6364,2,11),(5762,2,12),(0x4cd08,3,3),(7057,3,4),(5026,3,5),(6413,3,6),(4341,3,7),(5762,3,8),(6350,3,9),(5512,3,10),(0x3748fa,3,11),(5310,3,12),(27517,3,17),(0x42772f,3,36),(49813,3,43),(0x721b3,3,55),(2803,4,4),(6147,4,5),(4140,4,6),(5929,4,7),(4556,4,8),(4608,4,9),(6678,4,10),(5067,4,11),(5887,4,12),(2705,5,5),(6573,5,6),(5288,5,7),(6176,5,8),(6362,5,9),(5243,5,10),(6022,5,11),(5448,5,12),(2528,6,6),(7209,6,7),(5973,6,8),(4963,6,9),(6020,6,10),(5593,6,11),(6069,6,12),(2641,7,7),(6737,7,8),(6911,7,9),(4987,7,10),(6079,7,11),(5494,7,12),(3271,8,8),(5592,8,9),(5494,8,10),(5963,8,11),(5999,8,12),(2518,9,9),(5990,9,10),(5587,9,11),(6095,9,12),(2631,10,10),(6136,10,11),(5625,10,12),(2659,11,11),(5662,11,12),(60247,11,17),(0x9b57a,11,25),(0x11299a,11,53),(2884,12,12),(0xa7dba,12,31),(11336,12,43),(0x8392e,12,51),(0x458a7,14,36),(0x25d4f,14,46),(28671,14,49),(9774,16,25),(0x96c81,16,36),(748,16,43),(8525,16,51),(2629,17,17),(0x4c63b,17,36),(0x4f17c,17,55),(0x441fe,18,36),(0x20363,18,50),(95042,19,31),(0x2bfb9,19,36),(91563,19,50),(0x1dbcb,19,51),(38998,19,54),(41788,20,36),(132,20,54),(0x76280,22,36),(0x28561,24,45),(0x52b52,25,55),(0x33e6a,29,35),(20268,31,35),(0x447cd,31,45),(0x2bf62,31,50),(7503,31,53),(0x24ca1,31,55),(0x1e3c7e,34,50),(0x3d1e5c,35,49),(0x1a1a6f,35,52),(0x105f5b,36,46),(0x1c2b34,36,49),(0x70903,36,55),(0x9dd5e,39,55),(2432,42,54),(34783,43,45),(17749,43,46),(20010,43,48),(28746,43,49),(33986,43,50),(36417,43,52),(0xbbae2,44,50),(0x78f53,44,55),(0x8e853,45,49),(68611,45,54),(0x2163cc,46,49),(0x38eed,46,54),(0x51650,48,48),(0x423e6,48,50),(0x11ce02,49,54),(0x1d46d,50,52),(0x33a50,51,55),(0x9e9a0,52,55),(0x1231c0,53,55),(0x47bd6,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1037,![15,3,-8,18,4,0,-8,20,-9,-16,-34,40,20]),(1530,![10,-1,-40,8,-15,29,1,14,0,-9,5,-4,-33]),(497,![27,8,-5,22,36,-7,-29,-28,-40,-14,17,-13,-8]),(2046,![34,-5,-40,-29,28,-22,35,-30,14,28,-19,14,-6]),(544,![29,20,9,-40,-21,2,-10,18,-28,12,4,0,3])]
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
theorem conclusion : AffineWireTree.Solves t3254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3254

namespace W113Vega13.C08.N3257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,11937,0x110101021100,[.raw 2 0x35ddf5f 10 0x1320202040133022204]⟩,⟨2,0x207ac,0x110101021000,[.raw 2 0x35ddf7f 29 0x1320219381931012b28230a220220021a0c190a180a13020e32023719]⟩,⟨2,0x361a0,0x110120001110,[.raw 2 0x35dff57 31 0x138027d3602933001962d0c2b062a0126322001dc1964180a173c1104bf17]⟩,⟨2,0x3d5c9,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,63342,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,8349,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,46158,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x1a9c2,0x1001021110001,[.raw 2 0x1f7d5fd 31 0x7d3602933001962d0c2b062a0126322001dc1964180a173c1104bf17013802]⟩,⟨2,0x19813,0x120100111100,[.raw 2 0x37df55f 25 0x1e38053519321931012b6e221820021d0a11020f5a15012e02]⟩,⟨2,14946,0x1001011020011,[.raw 2 0x1f75ff5 25 0x133021e38053519321931012b6e221820021d0a11020f5a15]⟩,⟨2,35833,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12e021e38053519321931012b6e221820021d0a11020f5a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3257.length) := [(4333,0,0),(7714,0,1),(7415,0,2),(5961,0,3),(5998,0,4),(5617,0,5),(7705,0,6),(8297,0,7),(6295,0,8),(8129,0,9),(8554,0,10),(6778,0,11),(7770,0,12),(3291,1,1),(7470,1,2),(7788,1,3),(6717,1,4),(6588,1,5),(6256,1,6),(8195,1,7),(6949,1,8),(7767,1,9),(7948,1,10),(7081,1,11),(7391,1,12),(0x22f3d,1,17),(0x89998,1,35),(24035,1,36),(31454,1,43),(0x1f69b2,1,48),(3900,2,2),(9720,2,3),(7349,2,4),(6939,2,5),(4776,2,6),(7120,2,7),(8363,2,8),(6984,2,9),(6943,2,10),(7311,2,11),(7537,2,12),(0x261b6,2,35),(0x75b24,2,45),(0x1df7c2,2,49),(3331,3,3),(8783,3,4),(8847,3,5),(6810,3,6),(6132,3,7),(8041,3,8),(4976,3,9),(7273,3,10),(7641,3,11),(7309,3,12),(1230,3,43),(4367,4,4),(8974,4,5),(6441,4,6),(6395,4,7),(8466,4,8),(6633,4,9),(5912,4,10),(7902,4,11),(7158,4,12),(4888,5,5),(7006,5,6),(6781,5,7),(7736,5,8),(6543,5,9),(5799,5,10),(7825,5,11),(6442,5,12),(4749,6,6),(8094,6,7),(6608,6,8),(9246,6,9),(7341,6,10),(7053,6,11),(7047,6,12),(3881,7,7),(5881,7,8),(7816,7,9),(8247,7,10),(7345,7,11),(7243,7,12),(4789,8,8),(6031,8,9),(6679,8,10),(7355,8,11),(7808,8,12),(4061,9,9),(8041,9,10),(7561,9,11),(7469,9,12),(4113,10,10),(6528,10,11),(7370,10,12),(4091,11,11),(7402,11,12),(31400,11,24),(0x35428,11,53),(0x7c230,11,55),(3868,12,12),(22953,12,44),(0x276359,12,53),(0x51dcd,12,55),(8644,13,43),(72572,14,49),(7253,16,53),(0x872dc,16,56),(24339,17,44),(50337,17,50),(1883,17,51),(0x758d7,17,56),(0x283ad,24,35),(5195,24,43),(91366,24,51),(58332,24,54),(0x2be02,24,55),(1464,25,43),(13791,26,43),(60698,27,45),(0x538c0,29,36),(16001,29,54),(4261,30,43),(0x7f1ca,31,49),(0x52c83,31,50),(0x1f5c3,32,56),(0x17c9a7,34,53),(0x18d60e,34,55),(0x3089bd,34,56),(0xd94de,35,39),(39786,35,43),(0x942bb,35,49),(0xce830,35,51),(0x1a977c,36,53),(0x84174,36,55),(0xd93e2,36,56),(0x574d7,39,48),(45135,42,50),(14312,42,51),(52440,42,56),(12332,43,45),(5127,43,47),(89614,43,50),(3927,43,51),(14428,43,56),(0x6a067,44,50),(23608,44,54),(0x41b77,48,49),(0x965b0,48,50),(51452,48,51),(0xd1c77,48,53),(0xb7895,48,55),(0x15eec3,49,56),(0x558ef,50,53),(0xedb1e,50,55),(0x15d2d0,50,56),(0x88825,54,56),(0x2d684,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1351,![21,7,1,-7,-19,-40,3,4,5,7,17,-10,20]),(75540,![1,1,-3,4,0,-1,-1,0,1,3,-3,2,0]),(146,![12,13,-32,40,-5,-13,-15,3,8,31,-31,17,5]),(749,![3,-40,-17,22,-17,5,-20,-1,-2,3,30,-21,-8]),(1095,![36,20,-10,-29,-36,-34,14,26,-40,28,26,-3,3]),(72,![18,18,38,8,-12,-40,-40,-13,34,-16,15,-7,23]),(28961,![0,0,1,0,0,3,-2,1,-2,2,-2,-4,4]),(975,![1,20,-8,12,13,-6,-7,-2,6,22,-40,39,13]),(1778,![15,40,12,-25,-8,-2,10,-23,-9,-10,13,11,7]),(12906,![1,-1,-3,-2,-1,-2,4,0,1,2,0,0,1]),(22,![7,-12,-27,-20,-8,-18,40,-3,12,22,-2,-5,7])]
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
theorem conclusion : AffineWireTree.Solves t3257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3257

namespace W113Vega13.C08.N3260
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3260.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x56f8fae10784bc3de,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013a02]⟩,⟨2,0x87e37db60d2aa9f1c,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,0x29e2a6fc064df56bc,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012e02]⟩,⟨2,0x6aa4a4479a9d368c6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02012f02]⟩,⟨2,0x139582c756ddc046,0x110101021100,[.raw 2 0x35ddf5f 10 0x1320202040133022204]⟩,⟨2,0x28b10a73bb5bc995e,0x110101021010,[.raw 2 0x35ddf77 23 0x1320201040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x1ccab3d5acc02b2ae,0x1121001010001,[.raw 2 0x177ddfd 12 0x13801320131020b08012702]⟩,⟨2,0x17458c51021d871ca,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013a02]⟩,⟨2,0x66a33db581ed0e53c,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x2e04572965d6386d4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x177cce3a30aa15a14,0x110011000112,[.raw 2 0x35f5fd7 6 0x13902013402]⟩,⟨2,0x1b3befdc5ccc04d4,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x138020127020b04]⟩,⟨2,0x1e39544991d0eabfe,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x138020104013a0130012706]⟩,⟨2,0x248f3e8bc29f0bfe,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13302013a0130012706]⟩,⟨2,0x137b742386a7e3cd8,0x1101001210001,[.raw 2 0x177ddfd 8 0x138020b04012702]⟩,⟨2,0x34d152dc03c79e6b0,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013802]⟩,⟨2,0x7af73bc76a04ab16,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x204bd40620e470004,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3260.length) := [(0x26e95a61ec95afc708,1,18),(0x224f12b685cc2f490,1,19),(0x232f98b62927e6ce80,1,25),(0x10287ef11a5f05bc08,1,58),(0x20bbc8dacf662bb050,3,48),(0xfd84dcabcf2409ba6,9,55),(0xb68aaab4e3dab26d8,11,55),(0x20c2d0f5096b5080c,14,53),(0x183115265ef56f14c6,14,57),(0x7b2588ff2e75ef4e4,14,58),(0x8fe3af03d694eaa56,16,45),(0xba1103d3e19da214e,16,50),(0xa7c06236e2ee67200,17,56),(0x11844b8825384dea6,17,58),(0x68281fc575abe7234,19,50),(0x5234fe90d31002b8,24,34),(0x828dc2cf6471f5f28,24,46),(0x1a1ff1e62665a5326c,24,48),(0x384f2eb0861e6b2b4,24,50),(0xcb75f03ecc14f4302,24,56),(0xcf86ae0b39cbd2dc,25,43),(0x5042a3e095abd18dc,25,49),(0x190e52e4051c512712,26,48),(0x7d0f943eaa978efca,26,55),(0xb8d00fb9273c14090,26,58),(0x630aa160bd5574522,27,50),(0x2de2a7b89dd02c90c,29,31),(0x49d0dce0de5cfe304,29,36),(0x9f0068df1c1ad384c,29,44),(0x54623d66f46e5b91a,29,50),(0xc06b66b9692fa3c52,29,51),(0x23af0a4cd223e52efe,29,57),(0x6d135f69dec402c8c,31,34),(0x1a0b06e4695ffd0dd0,31,35),(0x685879774979ba0ee,31,48),(0x1b8df179e7c92e8cc,31,49),(0x2a2a52656d413bf4b0,32,36),(0x40a8921b430a68d38,34,43),(0x212ba5b342221938e,35,42),(0xfaf3124c23409500,35,43),(0xc60f11fa3d85769b8,36,50),(0x9b8669915e3c8ef6e,39,39),(0xfd6808dedb9c4da2,40,50),(0xe6071575f8fe43ee,41,50),(0x1e9e250370e4d617,42,45),(0x12e0cb3d50ee8f1c,42,50),(0x2ea9ed022304445,43,43),(0x26a62a2d49846e0a9,43,45),(0x34de4d698a43bbb15,43,48),(0x2c82674ad258f9dbb,43,50),(0x336d1765ad8e6ec0e,43,51),(0x41de6e1e5e56b4ca1,43,58),(0x6ce6b9677ae83fbf1,44,44),(0x5ad47495128b8224a,44,47),(0xb1be85a3dd1c43434,44,50),(0x172339cfd051b8c0e9,45,45),(0x12b3c02975bf78b777,45,49),(0x38cbf00682604b31f,45,54),(0xa5534021de7e8533d,48,48),(0x15bda1b34592b22c9e,48,50),(0x16ec2433dc0f0c2001,48,55),(0xbf89cba9e110f28b3,49,51),(0x266376619089f14656,49,55),(0x915f53777cbba61fa,49,57),(0x4df759f767f82bbec9,50,55),(0x1374b0c7166448c4a,51,53),(0x3e21f898a181ac576,51,56),(0x92748776049954815,51,58),(0xe0d2f2784c245b29f,53,54),(0x1aa63a799ab1762c3d,53,55),(0x17d009fe2a6f5c2c98,55,58),(0x39f64ac47f98ad00a5,56,56),(0x1dc42667fedbba32a5,56,57),(0x42340496f794ac4845,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3260 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3260

namespace W113Vega13.C08.N3262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xbe61db053d1bde019108,0x11012000011,[.raw 2 0x3d77ff5 31 0x13a02553b0539053605335a2d042b01b4240420021f04197411061001c819]⟩,⟨2,0x1b06c90b4fff295550d34,0x11021000011,[.raw 2 0x3d7dff5 23 0x13a02503b032b021f021a2018021320111e10040f5513]⟩,⟨2,0xf794e1ebf0311b5ed250a,0x110021000011,[.raw 2 0x35fdff5 26 0x13b02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x71ab768ca906229a0d20a,0x120101010001,[.raw 2 0x37dddfd 13 0x1932012b012a1907012d020904]⟩,⟨2,0x45dc368bd5cb0f98af2e4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3579eb12c7a6f1906ad18,0x1121001010001,[.raw 2 0x177ddfd 12 0x13801320131020b08012702]⟩,⟨2,0xe602aa0731e683993564,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x13dd93100eba230675554,0x1120100111100,[.raw 2 0x17df55f 27 0xf38053519321931012b14220620021d0a111210020f2d17013a02]⟩,⟨2,0x107aae071093850cefa86,0x110101021000,[.raw 2 0x35ddf7f 25 0x13202012b3222021d021a0c190a1802100a0e3c0228013715]⟩,⟨2,0x9d6a253a1098c2345760,0x110101021010,[.raw 2 0x35ddf77 23 0x1320201040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x3b7cccc687be3bad9c85e,0x120101011000,[.raw 2 0x37ddd7f 21 0x132023c31012a012946220a200a1a0a160e157811]⟩,⟨2,0x5b935515edbbe6a17f0b8,0x120011000011,[.raw 2 0x37f5ff5 27 0x13b020f38053519321931012b14220620021d12140a11020f2d17]⟩,⟨2,0xa5d5e2081aabe78f3fcc,0x120101111000,[.raw 2 0x37dd57f 28 0xa3819374632192d192c0129012846221e20041e0a19019117013102]⟩,⟨2,0x4a9362dcd2d38e882ee2a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x514d982a7daa4d84ff54,0x1021010000111,[.raw 2 0x1f77fd5 28 0x131020a3819374632192d192c0129012846221e20041e0a19019117]⟩,⟨2,0x9dcd501eb9dcb68472d2,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x35804fb4e5347f8e72d8,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013802]⟩,⟨2,0xd2dad033401286f9b8cc,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x138020127020b04]⟩,⟨2,0x2af82e452971473148aea,0x1001100111102,[.raw 2 0x1f5f55f 23 0x193732351934022b022a0a2114180a140a116413013b02]⟩,⟨2,0x381122d6852d9e62cc24,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020138020b04]⟩,⟨2,0xc7b68a29eed5b279fd0c,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012e02]⟩,⟨2,0xe6d7f967bf45be0224e6,0x1100100111102,[.raw 2 0x17df55f 10 0x1350224020b06013a02]⟩,⟨2,0x46193f8df2c12c4af0742,0x1020010101110,[.raw 2 0x1ff7757 34 0x12d0204a63602933505d530252b162a1e2601b42006f01d281c281b02a218148f17]⟩,⟨2,0xcf5e9fbef4907021ad4a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3262.length) := [(0x561d328e6562ff7f9ce70,1,41),(0x61c425f0d4cace760f8e,2,42),(0xfa75b7f6579dc99a3692,13,43),(0xaa78b5befb39431adf99c,13,55),(0x9f2aeed5a5a5d0c87277c,14,14),(0x3cd88032260a87c8317c,14,19),(0x219a793dc185e70574af8,14,53),(0xcc8436b8518540bd76538,14,55),(0xcb972c4d4a455cd9513e,15,43),(0x6bc01c70597fa1bc29f8c,16,16),(0x36ae60a6a2fdfc64a2718,16,33),(0xdd89c2d6583986bfe898,17,17),(0x1195b2f56eea49211349b8,17,19),(0x137f5357b81b1b85c115e,17,43),(0xa34aa3f0836ee12fe6868,18,35),(0x8b6b21d548d6e62867b44,18,59),(0x199e172e2b3d6eb2e9990,19,26),(0x6f30935776d8ec80f2b6,19,43),(0xa5974febceeb9dde2caec,19,59),(0x1950b4b840faff2b445e34,20,24),(0x30ed56a357a10d064578,22,22),(0x7ef1a987c89ea028c1c4c,22,45),(0xc66b5a63a3e7471883b78,22,53),(0x6ed6ca0fc84ac7084f48c,23,34),(0x52f85d15099dde7e77e4,24,24),(0x219ee7b6af096e7b14dce,24,43),(0x7f8ee2f84feb2ee4d32c4,25,49),(0x9b0188b56cd40002b93c,26,43),(0x3cc87622daa49cc0a1fc0,26,45),(0xb4f0f7882832ed67c532,26,53),(0xd1ea05c450235242fc600,26,54),(0x15e303848894a33cf3b92,26,55),(0x4a326b4a198347e94f7e,26,59),(0x3f875fa2fdea6602a69e,27,43),(0x27d77593f900f317653c6,27,56),(0x9e221a77b9c1ebfbe2bfc,28,55),(0x190637606149edd564aa8,28,59),(0x836f5b39d5cdf5302a82c,29,31),(0x2377441ed50aaf492619e,29,50),(0xb6fa480034109268fad0a,29,51),(0xd612f3792fa7a48186666,29,59),(0xef1bfb8949aebc7ba3708,31,34),(0x277cf072cd41838bd2a80,31,35),(0x50068375875226c49114,31,43),(0x84b1d425735634989707e,31,45),(0x3a427db7a8d8f4a2ab0c,32,32),(0x32fc05c150aa040428390,32,33),(0x491d2c869c031000d9c24,32,36),(0xbf2ee88d8eb221cc03fa,32,42),(0x934e31b5c6b4336a1c70,32,55),(0x48f032570b0fd2ff472e8,33,33),(0xbafe2efb86ed4d885e8c,33,54),(0x12fd7c93c1eba8b899a87,38,50),(0x1189b4ee11baef170e798,38,55),(0xa379bcccfa23134ca05,40,43),(0x40265068746c68806840,40,53),(0x8b0e41782cbaf61be45,41,43),(0x221b0a1c7d2087369bdd9,42,45),(0x8ac6935e40ededc27e5,42,50),(0x231d8aef7ac4c7565ba0,42,57),(0x1ebbfb9302035e05e3329,42,58),(0x5ac200780f40b03a201,43,43),(0x1640374317d16156aabf1,43,44),(0x20fb864dae1251fd7efea,43,59),(0x1707d70cfb7bec595d668b,44,48),(0x49275958db541f546a68d,48,48),(0x977ccd05014c7b731310,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3262

namespace W113Vega13.C08.N3263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2ee0902136504f069f320,0x12011000011,[.raw 2 0x3df5ff5 8 0x13a02013b020b04]⟩,⟨2,0xba9bb100ac24ed7a9e2c8,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013b02]⟩,⟨2,0x115dd6a959b26ac24d6de0,0x110011000211,[.raw 2 0x35f5ff5 6 0x13902013b02]⟩,⟨2,0x1900841206408ad405528,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013b02]⟩,⟨2,0xe42b67b0b78a8a24dfe8,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02012f02]⟩,⟨2,0xa6d3d169617f34dee6330,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13b02013902]⟩,⟨2,0x10a46245271ca0361f0b28,0x120101010001,[.raw 2 0x37dddfd 13 0x1932012b012a1907012d020904]⟩,⟨2,0x373a62ee074ea98150b48,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x3e6f651a8d8be02baf8c8,0x110101021000,[.raw 2 0x35ddf7f 25 0x13202012b3222021d021a0c190a1802100a0e3c0228013715]⟩,⟨2,0x1777299ea7d9eb93f5e90,0x10211000011,[.raw 2 0x3df5ff5 10 0x13a022404013b020b04]⟩,⟨2,0x3c4319ebede1b3ed63218,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,0x8202e20c66453eb04d4c8,0x1120100111100,[.raw 2 0x17df55f 27 0xf38053519321931012b14220620021d0a111210020f2d17013a02]⟩,⟨2,0xd3555f1bffc27af430108,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020138020b04]⟩,⟨2,0x3eddae72cfcf66693df48,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x138020127020b04]⟩,⟨2,0x6c7417c10cae8c57bcec8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x73a3cdde30e4ca31957e8,0x1121001010001,[.raw 2 0x177ddfd 12 0x13801320131020b08012702]⟩,⟨2,0x222de2e2e08142b898860,0x1100100111102,[.raw 2 0x17df55f 10 0x1350224020b06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3263.length) := [(0x32e2a8271253015d682240,1,16),(0x44c900668ebfbdc736978,1,41),(0x42a05fdd79004e56a5cb0,11,13),(0x12ca27a3c2ba19df3a5520,11,18),(0x3065371f9df66f3bae5a8,11,43),(0x145a6438300d7dc97143a,13,43),(0x1c5b68da430a197a65a68,13,51),(0xa9f920d713905eb042150,14,14),(0x7cca60fe6e16352caece0,14,17),(0x2f5a1307b919e6f1a5b0f0,14,35),(0x3fb891679c0974eb75e80,14,54),(0x4bd41f959fc9cce13684ee,14,55),(0x24f4bcec45cfd68c64e70,16,26),(0x282640c3726fbfc83488a,16,43),(0x23c8285f768c954cc09e98,16,45),(0x1143eb34b4e73b082f5ab8,16,50),(0x10da0bfcdfe8bea361a120,17,17),(0x7cdb1034dca6223ef5e30,17,19),(0x3bff5cfaa5ac00b5beac,17,43),(0x40561eaa08581d9e230d90,18,35),(0x40d0199dabc7eb8493930,18,43),(0x1bf279bdb9d64e9fc38d68,18,50),(0x106d7126ed28889ad8c568,19,44),(0x8c11f5a0bd071b648b8f8,19,51),(0xe9d1e5b852e43e171f590,20,50),(0xf7cec70c7d762815532e8,22,45),(0x10d06f0fc2be1e2e8a78c0,22,48),(0x4df97d983f06c740ec3d30,24,34),(0xa8ac36b4643671f3f6a78,24,45),(0xecc1635fd469f756bec00,24,49),(0x5c538fdbb3ebc24b2f670,25,34),(0x7489601631d0dd2bc8b2,25,43),(0x10d7d991199181ede9c3f8,25,49),(0xb32a9a5478e00eb1e34c8,25,53),(0x417d2853605b25114e508,25,56),(0x1660ef4ee0da8d756efa0,26,43),(0xeeae486fd29ea6e90bde0,26,54),(0x43e1d77abe03ff809970,27,50),(0x419e0468a86e401dbc5a0,29,30),(0x175fd4aef2f7f2d98cd3c0,29,36),(0x116a537f029e1ba599de28,29,50),(0x3027efec4d3e384a86118,29,51),(0x23965f7970687c995c428,29,57),(0x1ebffc034f6110bd3e330,30,34),(0x2fdccf9057ae224044434e,30,55),(0x1a7d6ba0cfd33cfe3bc0e0,31,34),(0x38bc8778840045661105b0,31,35),(0x3475053e30895e4cb7088,31,45),(0x26dbd7f1ade12567a053b0,32,36),(0xa6c94eb29354552f72ed8,32,55),(0x580ef8a71de2d38be3060,32,57),(0x19ad619ca3fbf14fa34558,33,50),(0x543bb64f86dbd86a61e28,35,42),(0x1a2350bdaefa517ceaa05c,39,39),(0x8ce013d1aebc70595dac,40,45),(0x36079f564b860eb7f6714,40,50),(0x15d1618a51773ae2e700,42,45),(0x20309b96342de354d3f9c,42,50),(0x4b2af32c554b20a25e65c,42,57),(0x22b142dd0ec261a78391e,43,44),(0x4dbfc36de85b3fff55e30,43,50),(0x29ec0e18fdac962a0308c,43,51),(0x159592984fea718ce985,43,54),(0xf20dd9cecfa7164915f7,43,55),(0xa978a7439670baf44bda7,43,57),(0x13f5c43c27ea01a1b6fbc0,48,54),(0x8510d8d9bea8ea6fb65bc,48,58),(0x21539d489003f3bd31b5b0,49,51),(0x70379331d9a3c7f4a2d04,51,52),(0xd61be351611bc47200124,51,53),(0x836659cca4711cd45b90c,53,54),(0x6e232fa6de1d0df229780,54,54),(0x33624e674372a850635dbd,55,57),(0x2e182939d55a356563de7c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3263

namespace W113Vega13.C08.N3264
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3264.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1fa3848556c3fb1f5f2c608,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f020139020204]⟩,⟨2,0x35a8b8d784b81fbcfd815d0,0x110211000111,[.raw 2 0x35f5fd5 27 0x19330c2b022a04a6240a210a1f781e781b0a0f6e0e04f115013902]⟩,⟨2,0x22bf783388c0d85a48f2600,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,0x1d5ca136967558d8c593630,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020204012f02]⟩,⟨2,0x237abaa018fffbb22301148,0x1001200111000,[.raw 2 0x1f7f57f 27 0x1390219330c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0xe8d5fd3d9fff5976c67550,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13902012f020204]⟩,⟨2,0x343c4c93e72d56523a6a138,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x138020127020b04]⟩,⟨2,0x190aeaf3d21178748411d80,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,0x2640d27ee6678ed0b048f88,0x1020100111100,[.raw 2 0x1fdf55f 32 0x2c53902ac3101af2d072b012a012602ac240a2101b42002ac0c03db15012f02]⟩,⟨2,0xcf668d8fa9925ecc63b388,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x46b7c9b248109852b8dcc0,0x110101021010,[.raw 2 0x35ddf77 23 0x1320201040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x36048492640a364ced94590,0x120101011000,[.raw 2 0x37ddd7f 21 0x132023c31012a012946220a200a1a0a160e157811]⟩,⟨2,0x8f94aa340cccb083f3c810,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1a0a2086e1097fc6e0a6ba8,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020138020b04]⟩,⟨2,0x409867cfd2cb3e7d64e0a0,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201320222020206]⟩,⟨2,0x58372ccb8fe07f7e0fbf90,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3264.length) := [(0x37e2560f5dccd11e08032e0,11,13),(0x1161f34ff1a85393327891f0,11,16),(0x5d23f740eaaf38fb83c0408,13,55),(0x1c8e6312bae471e77b57aa0,14,14),(0x374f06bcce4524d82407c0,14,26),(0x897527e833a592cc416c100,14,35),(0x1a27ae45ca379cd54bb7580,15,35),(0x473c4368c14254201c4e7a,15,43),(0x220b4c2c45e2d5d8c3e53b8,15,45),(0x764db5788cf02dc649a0c10,16,26),(0x28a2fd52c1ddb341b870b80,16,45),(0xabba968bab0354c7c725128,16,50),(0x4218fd007b1192713045560,17,17),(0xcc7511c20342a3881b2600,17,19),(0x366c32f1f230c6f9762e6a,17,43),(0x19310424c43a15e36ac4890,17,56),(0x80b883f1dc26f397d15e858,17,57),(0x6fa4c325079b414aa7b964,18,43),(0x3c20a3c382bf87881b3c0d8,18,50),(0x3b679b67ef51b5384bd118,20,48),(0x11c88683267107887066410,22,45),(0x199fbf6123b5c004327e078,22,51),(0x14f8669e6c88566c744ca48,23,57),(0xdc9cb042e4ee0d490fe10,24,35),(0x83a2e83bc5d84c147f12570,24,39),(0x18ef74e336a39b9ae39e08,24,43),(0x370fb479f8b75a6adc07708,24,45),(0x224b0c915c2d85c8fd7a18,24,48),(0x569226f86bb6d6242a2fe0,25,25),(0x11a874aa5d9a552623e460,25,27),(0x1dbe7b90101bed8257aad18,25,47),(0x3b7dbfb0bce8d43d0dc7d38,25,51),(0x4ab160b0fb0720ed695c08,26,43),(0x900cc4bd6ff441d216cb90,26,45),(0x19fa7dee3d92daa78fde410,27,48),(0xd38c7de445f7a5e53e2930,28,50),(0x356d70b676fc21b275a7ae0,29,30),(0xe6f53e202ecfc7f33b5930,29,31),(0x3842add76fc0ab3cbaf8908,29,50),(0x16017c6d6625adbd77d1cd0,29,51),(0x70ddce2194c8c86ee9660,30,42),(0x2e2ef19891ab56eb3eb730,31,34),(0x4a5f602970f4f2bdfd6fad0,31,35),(0x3102e9df578ab4b2ca8500,31,42),(0x81635f525e5cbbd33dd8d6,31,43),(0x320c51f0e1d3a68ebd56238,31,45),(0x11300ea94c947a96bfc41fd0,32,36),(0x3479d04e7f05bcc00143b78,32,50),(0x2b0e091bf96b5294295ab18,33,50),(0x9c475e03c0dd99837a0890,35,38),(0x55b76f632b00f211d2a320,35,42),(0x1a9bfe76a838e3f9ccb37,38,43),(0x1da25763a5d2c8ec3ec3a0,38,55),(0x14d2b5ff66a2e4b9c149ba0,38,57),(0x3e43a1ac38e293330b30d60,39,39),(0x7a6d068d8705fac53d8b78,39,42),(0x198dbfab08d913d09cf3ec,40,45),(0x1ac5bdcf0691ac410287c4,40,50),(0xab578527c6452b059fa9c,41,47),(0x3a6b70dd5954e57fb02a0,41,48),(0x1b9c78e5f79d4a80da8a10,41,50),(0x13761cec87dc7632e46638,41,51),(0xe578d534abc58e5840fcc,42,48),(0xc68fcb18f4d913929c3a,43,43),(0xa3a8ff1c986ad7beb6f94d,43,44),(0x2971cd528c07f11bd0e214,43,48),(0xd52e4e9624a669348716ed,43,50),(0x1a307ecad8889ea591589a1,43,51),(0x8252d078cdbecbc1222a92c,45,54),(0x48ca5f722af6987b4bd038,46,48),(0x1c3bb4d35af9eaa98741640,47,51),(0x6031842844ff340a5ae30c4,48,48),(0xccb540152f219cf406a8d6c,53,54),(0x5e8d85d7a0ad9553d1d00f0,53,56),(0x453a43022a4e8fd7b73e240,53,57),(0x7abf44870636b14525d448c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3264 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3264

namespace W113Vega13.C08.N3266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3f671e7d61e9546e121330,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x35eaa6a0b54a54471a6a0,0x110101020011,[.raw 2 0x35ddff5 32 0x7d380196327d2d0b2b062a01fa240a21321e6e1d0a190a1003a9170137020304]⟩,⟨2,0x7ec011c0d0250ee0d6510,0x1101001210001,[.raw 2 0x177ddfd 19 0x193819371936192c012b012a3223320f012702]⟩,⟨2,0x2a531363b3f941022c490,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x18d2affa393fcf927097f0,0x1001020111100,[.raw 2 0x1f7f55f 10 0x137020304012f022404]⟩,⟨2,0x2c916dc798fb8242909b0,0x1101001020011,[.raw 2 0x177dff5 11 0x13802012b192701261907]⟩,⟨2,0x307801c62a48e23c2d850,0x110101021011,[.raw 2 0x35ddf75 27 0x2d3837363732022b2d270221161e181d181a021902106e17013702]⟩,⟨2,0x161bd1565de222b1dcf2e0,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,0xbbaa956a470cdbb8fc0,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,0x196fc318587c3e190b5050,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x317d7e1027165bf994140,0x1101001010012,[.raw 2 0x177ddf7 12 0x13802013501300127022408]⟩,⟨2,0x31418b58ba4e3a29efb60,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306012f02]⟩,⟨2,0x13f1dd98f8a5f03329cc80,0x110121000011,[.raw 2 0x35ddff5 10 0x12f0224040137020304]⟩,⟨2,0x7c135bb11992a14a8d980,0x110121001011,[.raw 2 0x35ddf75 10 0x12f0224020306013702]⟩,⟨2,0x6947397e17617d8a7a240,0x1001010120111,[.raw 2 0x1f777d5 28 0x1938029337062b0b2a19273221321d01a01a3219321004a615013202]⟩,⟨2,0x4e59007a0726844d6e070,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012e02]⟩,⟨2,0x2ef4fa6515043abfe40c0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3266.length) := [(0x4d2da5de5421aba9a02840,6,27),(0x6c6652d0b08c74a4de5c00,6,29),(0x1b3d2b78b67ca268d1d500,13,56),(0x40ddef8ac7da4ab6efcac,15,43),(0x2ccedd7523c5128ce5f80,15,56),(0x424dc5a60601e55b8d60a0,16,35),(0x534b06326d245c5d13cfa0,16,36),(0x1f8c8a5434d1720cda3f4,16,43),(0x183abbe7a279bf7f3c6b70,16,54),(0x2cdf3efc908292f828716,17,43),(0xe940856951f06b16c710,18,43),(0x1329a0a0a905e55e24d40,19,56),(0x1db09ac0eddc14800a34c0,22,35),(0x14b209e0f1b2faa9e2e60,24,24),(0x414b33e5d60af7abdbc2a0,24,54),(0xee693575a30c5b8a35500,24,55),(0x2fd5796d2c9a4b25d2a0,25,25),(0x148eb3559432a876c5e40,25,29),(0xef2b5f21df0377bd1d20,25,34),(0x75f72699cf814771dba970,25,44),(0x3e4fea1cd7a1898a166fd0,25,48),(0x11a8ea0f46f8cf4f014430,25,49),(0x5086e2265212f7544991d0,25,52),(0x220347ff2684b2cb5c1580,25,55),(0xc85459a991c83723e4a00,25,56),(0xea555bcb3d0c1c96704a0,26,36),(0x1fadb369aee3e6e4b036d0,26,45),(0x13bb3d0a8ca73567ab9370,26,54),(0x2bd5b8ab2acbe614fcb560,27,36),(0x47917d9e55de1501d7e80,28,48),(0x9a1e2474bc5c46237490,29,42),(0x1d3164eaffd7e567048130,29,46),(0x182910184f8d46c0cef980,29,48),(0x292cbc1b44a2af22eac8c0,29,54),(0x940b84bdb9a4f0dcac95a0,30,35),(0x6244e42503f55fae1baaa0,30,48),(0xd87f62b0fcdfd24dfc54a0,30,56),(0x167474c1ecb54a86597980,31,31),(0x12145a54a873bfa1e8bf8c0,31,35),(0xc6ec3b7d016961f0d27fc0,31,36),(0x28d5b6e4c4488b0d472d10,31,48),(0x1542bf70c2d75384461820,31,50),(0x103710bfc10cfa1f8e1e0,32,42),(0x3aa54eb1363404a9cec0,32,53),(0x35bc26fca2d80df18de020,33,36),(0xcaf08bd5f76d7ae11aa0,33,42),(0x9196983b217989204520,34,43),(0x8b7a43cbd2b86e1bb9b890,34,54),(0x27f91735504864cda0db00,35,35),(0x89c780932bd8e0ad5f120,35,42),(0x1470c7c8a3e3da6d1ae890,35,43),(0x3508aabef73b5571dac78,39,42),(0x528caa770ee44027568a78,39,48),(0x25db593db086353b6a9638,39,54),(0x2a97d8346eb814da69318,42,50),(0xe4bc57720ceaf347ec4,43,43),(0x1139e573d8b7f318b41f5f,43,48),(0x106a9f20abee99dc93baed,43,50),(0xd7c3fc77cc7250eeab818,43,53),(0x2cdfd50f5cb6392122a7,43,54),(0x998ebcee354dff2b8a454,43,55),(0x27e0046892cded5c7f8031,43,56),(0x4acb3c9c286ab68ef24240,44,44),(0xbeca34c6eb609cbc2c8b0,44,48),(0xbc7c51b311f732ac103210,44,50),(0x24d5fc6593fae3962c2738,44,54),(0x9c890f13d7064179ac2e80,45,53),(0x1131072c28685aa0eb9c760,46,49),(0x9cf2bf7f056a9c2ee47bf0,46,53),(0x806ce7c884f9fdafc10740,47,54),(0x11b63141287d2e3d055848,50,52),(0x2672398fe1bfcbb4b23210,50,53),(0x953984a0abd06e000a7358,50,54),(0x4b5329e155962bbd31c8,54,55),(0x85e12edc085ab813efd2d8,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3266

namespace W113Vega13.C08.N3269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,97068,0x110101020011,[.raw 2 0x35ddff5 26 0x19639019632062b01290a213c1d3c193c1002c5110137020304]⟩,⟨2,0x32518,0x110020001111,[.raw 2 0x35fff55 12 0x13a020137012e012c022408]⟩,⟨2,69860,0x110101020001,[.raw 2 0x35ddffd 15 0x1932012b012a190701370203020106]⟩,⟨2,28658,0x110121000011,[.raw 2 0x35ddff5 10 0x12f0224040137020304]⟩,⟨2,0x1c0d4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,7226,0x110101000211,[.raw 2 0x35ddff5 8 0x139020137020304]⟩,⟨2,94535,0x121101010001,[.raw 2 0x375ddfd 36 0x3c23804a63602933505d530372b162a302608a41d281c281b6e1801b41117d119012d02]⟩,⟨2,2203,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020304013902]⟩,⟨2,81498,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306012f02]⟩,⟨2,78562,0x120100111100,[.raw 2 0x37df55f 25 0x53a0539053705350a3214220420021d021802101415012e02]⟩,⟨2,45324,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020133020b04]⟩,⟨2,79781,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x133020138020b04]⟩,⟨2,32263,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013802]⟩,⟨2,5420,0x1020010101110,[.raw 2 0x1ff7757 36 0x12d0203c23804a63602933505d530372b162a302608a41d281c281b6e1801b41117d119]⟩,⟨2,56597,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3269.length) := [(9949,0,0),(18224,0,1),(17754,0,2),(17082,0,3),(18978,0,4),(18927,0,5),(18850,0,6),(18417,0,7),(18705,0,8),(18448,0,9),(18716,0,10),(18350,0,11),(18135,0,12),(9734,1,1),(18657,1,2),(18309,1,3),(18956,1,4),(18106,1,5),(19628,1,6),(18315,1,7),(18651,1,8),(18998,1,9),(18919,1,10),(19235,1,11),(17361,1,12),(0x6108f,1,25),(0x57b165,1,35),(0x26aebc,1,36),(0xaa4d7,1,48),(0x96db0,1,51),(0xc07da,1,54),(0x2427a6,1,57),(0xcdfd6,1,58),(8930,2,2),(19230,2,3),(19550,2,4),(17881,2,5),(19775,2,6),(17745,2,7),(19401,2,8),(18244,2,9),(19177,2,10),(19746,2,11),(17063,2,12),(10222,3,3),(17686,3,4),(18921,3,5),(18423,3,6),(19049,3,7),(19347,3,8),(18678,3,9),(18533,3,10),(18694,3,11),(19867,3,12),(0x33dca,3,19),(0xe0c03,3,48),(0xce331,3,54),(0x4cebec,3,55),(8464,4,4),(19129,4,5),(17904,4,6),(19790,4,7),(18258,4,8),(19000,4,9),(19046,4,10),(17547,4,11),(19799,4,12),(9475,5,5),(18865,5,6),(18247,5,7),(18571,5,8),(18771,5,9),(18157,5,10),(19192,5,11),(18200,5,12),(9141,6,6),(19431,6,7),(17514,6,8),(19834,6,9),(17861,6,10),(18353,6,11),(19745,6,12),(8972,7,7),(18994,7,8),(18520,7,9),(18365,7,10),(19193,7,11),(18269,7,12),(9121,8,8),(18384,8,9),(18724,8,10),(18511,8,11),(19229,8,12),(9921,9,9),(17542,9,10),(19115,9,11),(18927,9,12),(9693,10,10),(18503,10,11),(18059,10,12),(9185,11,11),(18580,11,12),(9525,12,12),(6560,14,51),(0x48444,14,57),(6389,16,43),(40742,16,51),(0x55493,16,57),(66961,17,25),(38307,19,31),(17266,19,43),(35205,19,51),(0x22925,19,56),(0x2a0b0,19,57),(0x4033e,24,36),(0x1bcbf,24,50),(32207,24,55),(9681,25,43),(0x43e54,25,44),(0x32ac9,25,51),(0x233dc,25,52),(0x21eb6,25,53),(2341,29,45),(3304,29,50),(0x5e5dc,31,50),(71364,35,44),(0x580f3,35,51),(0x1416cf,35,54),(0x478af,35,57),(0x179a13,35,58),(0x226f1,36,44),(0x2e6be9,36,45),(0x22da1,36,50),(0x913a9,36,52),(0x487c6,36,53),(830,42,43),(47040,43,48),(47052,43,50),(12211,43,54),(30473,43,55),(0xcae19,44,50),(0x52a9f,44,54),(0xcc14b,45,48),(14169,45,51),(0xad84f,46,46),(0xe2596,46,57),(0x6bac1,47,54),(0x4faab,47,57),(0xccc2e,47,58),(0x1b61f,48,50),(12535,48,53),(0xfa1e7,50,51),(0x15da98,50,52),(98920,50,54),(0x1f3a93,50,57),(0x21254,50,58),(0x9bc2a,51,55),(0xc27a7,54,58),(0x4b167,55,56),(0xe35f2,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1705,![15,15,7,9,24,-12,-22,-15,-25,-9,-13,40,20]),(814,![34,-3,-3,-40,15,-6,-26,-9,-7,-35,27,-18,-32]),(357,![11,-19,-22,29,-18,-25,-11,25,-40,28,28,10,-24]),(776,![11,-14,-3,3,-17,40,-12,-5,4,-1,-13,22,-19]),(547,![11,-40,-22,18,14,4,-16,2,5,-12,-9,-22,31]),(1563,![32,2,-24,-39,14,11,26,3,-27,40,-33,-10,7]),(638,![10,15,40,-9,-34,14,-36,27,-21,8,-2,-25,30])]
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
theorem conclusion : AffineWireTree.Solves t3269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3269

namespace W113Vega13.C08.N3270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa41bca0,0x110101020011,[.raw 2 0x35ddff5 26 0x19639019632062b01290a213c1d3c193c1002c5110137020304]⟩,⟨2,0x6267a4d,0x110101020001,[.raw 2 0x35ddffd 15 0x1932012b012a190701370203020106]⟩,⟨2,0xbe59fba,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306012f02]⟩,⟨2,0x23ea4f7,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x1673524,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x488f724,0x110101000211,[.raw 2 0x35ddff5 8 0x139020137020304]⟩,⟨2,0x1f3d096,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x5775c3e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3cfdc36,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x133020138020b04]⟩,⟨2,0x36f2274,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222040132020204]⟩,⟨2,0xe841db,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013802]⟩,⟨2,0x38b7562,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020304013902]⟩,⟨2,0x4003f60,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3270.length) := [(0xb075b,0,0),(0x15faae,0,1),(0x15fa73,0,2),(0x15ff09,0,3),(0x160946,0,4),(0x15fd7b,0,5),(0x15f81f,0,6),(0x15fdeb,0,7),(0x15f4a8,0,8),(0x15fb72,0,9),(0x15fe14,0,10),(0x15fb3f,0,11),(0x15fe4c,0,12),(0xb04af,1,1),(0x160329,1,2),(0x15fc39,1,3),(0x15f8c2,1,4),(0x15fc8b,1,5),(0x160531,1,6),(0x15ff0f,1,7),(0x160147,1,8),(0x1600b7,1,9),(0x160144,1,10),(0x160059,1,11),(0x160208,1,12),(0x9b1fd5e0,1,35),(0x44cff84,1,43),(0x812fb3b,1,48),(0x1911d9e9,1,50),(0x1c021460,1,54),(0xf333941,1,57),(0xb007f,2,2),(0x15fcd8,2,3),(0x15f845,2,4),(0x15ff77,2,5),(0x160328,2,6),(0x1600fa,2,7),(0x160178,2,8),(0x16012b,2,9),(0x160119,2,10),(0x160108,2,11),(0x15ff81,2,12),(0x318ff40d,2,54),(0xafe70,3,3),(0x15fd69,3,4),(0x15fea7,3,5),(0x15fd84,3,6),(0x1601fa,3,7),(0x15ff04,3,8),(0x15fea7,3,9),(0x160267,3,10),(0x15fdf0,3,11),(0x15fd33,3,12),(0xb07ec,4,4),(0x15f959,4,5),(0x15f9dd,4,6),(0x15fa39,4,7),(0x15fbaf,4,8),(0x15fb61,4,9),(0x15fe60,4,10),(0x15f83f,4,11),(0x15fa2c,4,12),(0xb00f9,5,5),(0x15fdac,5,6),(0x160351,5,7),(0x15ff7e,5,8),(0x15ff69,5,9),(0x1600f5,5,10),(0x160084,5,11),(0x15fea8,5,12),(0xb0208,6,6),(0x15feb6,6,7),(0x1603ae,6,8),(0x160112,6,9),(0x160071,6,10),(0x160022,6,11),(0x160181,6,12),(0xb00f8,7,7),(0x15fe27,7,8),(0x15ffd2,7,9),(0x15fdc5,7,10),(0x1601c4,7,11),(0x16026d,7,12),(0xb045e,8,8),(0x16009c,8,9),(0x15ff49,8,10),(0x160100,8,11),(0x15fc4b,8,12),(0xb0063,9,9),(0x15fff3,9,10),(0x15ff9c,9,11),(0x160168,9,12),(0xafe5c,10,10),(0x1601ed,10,11),(0x160080,10,12),(0xb000d,11,11),(0x15ff81,11,12),(0xf78ee6,11,43),(0xb611815,11,45),(0x26227e2f,11,53),(0x3062d69d,11,58),(0xb024b,12,12),(0x11b7b7e,12,43),(0x1a9073d,16,57),(0xc0d961b,17,36),(0x2a77bc,17,43),(0x64bc4c9,17,58),(0x854edd6,19,35),(0x598ad24,19,45),(0xca544b1,19,50),(0xd57615,19,51),(0x8455875,20,36),(0x12a84f12,24,58),(0x12d918c9,29,35),(0x9ca7088,29,54),(0x29dc3d0,31,34),(0x1a92cac,31,58),(0x4c6daa20,34,36),(0x1c0a72fd,34,45),(0x2a0393fe,34,50),(0x9c77ef,35,43),(0x6a00edc9,35,47),(0x3446a6ba,35,49),(0x3cc4b816,35,51),(0x388b85ae,35,52),(0x30054634,35,54),(0x52c9f0d4,35,57),(0x5eb98c4c,36,45),(0x11186802,36,49),(0x7273b549,36,50),(0x35fa9904,36,53),(0x19177734,36,57),(0x419ac78c,36,58),(0x27a0fd80,39,54),(0x8d304,43,43),(0xf840b1,43,50),(0xf12027,43,54),(0x2430fdc,43,58),(0x46cdb63,44,45),(0x22ec083a,44,58),(0xc411fbd,45,48),(0x12915296,45,52),(0x2e756706,45,57),(0x4f02880,47,48),(0x4ffd7310,47,54),(0x2847c76c,47,57),(0x78062b5,49,54),(0x1e8d3ef6,50,52),(0x60bb2585,50,54),(0x10234555,50,57),(0x11cc0190,51,54),(0x4e267cf,51,58),(0x2adffaf6,53,54),(0x19ffb5b9,53,55),(0x27941122,54,55),(0x3d81713c,54,57),(0x1a4013c7,57,57),(0x14de540d,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x57c02,![9,10,8,23,12,7,1,4,-8,3,-40,38,21]),(0x8761c,![17,40,-7,-23,21,-38,26,-17,-27,11,7,-9,21]),(0x411622d,![0,1,-3,1,0,1,2,0,-1,1,0,2,-4]),(0x7afbc,![26,5,6,-11,-40,13,-8,22,-33,1,15,13,5]),(0x91ddd,![35,-40,-23,8,34,1,-26,-3,-30,-2,-3,-17,0]),(23830,![9,28,25,22,14,-26,-34,0,-1,-40,21,14,-29]),(0xf2eed,![10,10,-10,-40,-20,-22,7,14,-10,4,31,-9,-13]),(0xbd9ca,![20,23,-36,2,22,-3,40,-8,-34,28,-24,15,7]),(0x195f74,![7,-10,-2,28,4,20,-11,19,-19,-2,-29,16,40]),(0x1ea3eb,![38,40,-4,-20,-16,-19,10,12,-35,2,12,-12,22]),(0x30fe6,![36,-7,-15,11,40,-7,-25,-11,-14,-25,-1,-6,-25])]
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
theorem conclusion : AffineWireTree.Solves t3270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3270

namespace W113Vega13.C08.N3271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1df7f,0x110101020011,[.raw 2 0x35ddff5 27 0x1432052d012b46241e23021e101d0213080e1e013c150137020304]⟩,⟨2,0x396a4,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1390219330c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x2057e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,39041,0x110101020001,[.raw 2 0x35ddffd 15 0x1932012b012a190701390202020106]⟩,⟨2,78720,0x1000120111100,[.raw 2 0x1fdf55f 27 0x2d392d37322d022b01be24141f021916181411020f019615012f02]⟩,⟨2,0x18d51,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,25833,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,63085,0x1001010120001,[.raw 2 0x1f777fd 15 0x1939012b012a190701320202020106]⟩,⟨2,31171,0x110121000111,[.raw 2 0x35ddfd5 27 0x19330c2b022a04a6240a210a1f781e781b0a0f6e0e04f115013902]⟩,⟨2,38263,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013802]⟩,⟨2,19969,0x121101010001,[.raw 2 0x375ddfd 36 0x3c23804a63602933505d530372b162a302608a41d281c281b6e1801b41117d119012d02]⟩,⟨2,2172,0x1000100111102,[.raw 2 0x1fdf55f 8 0x135022404012f02]⟩,⟨2,6554,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012e02]⟩,⟨2,8661,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020133020b04]⟩,⟨2,37273,0x1020010101110,[.raw 2 0x1ff7757 36 0x12d0203c23804a63602933505d530372b162a302608a41d281c281b6e1801b41117d119]⟩,⟨2,57143,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3271.length) := [(1988,0,0),(3115,0,1),(3150,0,2),(2775,0,3),(4336,0,4),(3404,0,5),(4188,0,6),(2748,0,7),(3373,0,8),(4394,0,9),(3670,0,10),(3774,0,11),(2761,0,12),(2230,1,1),(2923,1,2),(4402,1,3),(3991,1,4),(4194,1,5),(2343,1,6),(4685,1,7),(2941,1,8),(3443,1,9),(3443,1,10),(2147,1,11),(4136,1,12),(0x80fe8d,1,35),(0x1d5f6,1,43),(0x9fac5,1,45),(0x2e7d4d,1,50),(0x25525f,1,54),(2225,2,2),(3876,2,3),(2642,2,4),(3479,2,5),(3822,2,6),(3820,2,7),(4301,2,8),(3263,2,9),(3778,2,10),(3738,2,11),(4371,2,12),(0x7a21b,2,54),(2381,3,3),(3041,3,4),(4340,3,5),(2305,3,6),(4086,3,7),(4016,3,8),(2008,3,9),(4582,3,10),(0x6ed57,3,11),(3836,3,12),(0x2a57c,3,16),(0x21f61,3,19),(0x182e71,3,55),(2452,4,4),(3560,4,5),(3717,4,6),(3214,4,7),(2767,4,8),(4465,4,9),(3004,4,10),(3752,4,11),(2817,4,12),(2034,5,5),(2730,5,6),(3989,5,7),(3515,5,8),(2760,5,9),(3910,5,10),(2998,5,11),(3618,5,12),(2560,6,6),(2866,6,7),(3757,6,8),(4923,6,9),(3112,6,10),(4876,6,11),(3390,6,12),(7380,6,19),(0x54033,6,34),(5794,6,42),(2122,7,7),(3784,7,8),(3164,7,9),(4028,7,10),(2282,7,11),(4321,7,12),(2108,8,8),(3084,8,9),(3699,8,10),(4104,8,11),(4137,8,12),(2791,9,9),(2532,9,10),(4365,9,11),(3510,9,12),(1788,10,10),(4220,10,11),(3733,10,12),(2037,11,11),(2693,11,12),(90804,11,17),(0x1662f4,11,35),(0x1ae6a,11,44),(0x361a2,11,53),(2473,12,12),(97486,17,19),(0x8220b,17,36),(6121,17,43),(12898,17,48),(0x7604f,17,57),(27276,19,31),(82193,19,50),(95440,19,51),(0x4fdda,20,36),(0x43a96,24,35),(0x62805,25,49),(0x286ab,25,57),(29687,29,35),(7007,30,54),(59335,31,34),(0x6c7dd,31,35),(0x64867,31,54),(0xd0b9d,34,36),(0x66b95,34,51),(3959,35,43),(0x60b7f,35,47),(0xea372,35,52),(0xa4f67,35,54),(0xeeb24,35,57),(0x1e6403,36,44),(0x653a4,36,45),(0x27be2,36,52),(0x39d90,36,53),(41291,36,56),(0x21697e,36,57),(0x2af40,39,54),(2531,43,45),(13382,43,53),(69351,43,54),(74939,43,57),(0x66211,44,54),(0xc506e,44,57),(0x1176d8,45,49),(0x1e911,45,52),(0x2e0c2,46,48),(0x5ec11,47,54),(71849,48,48),(48340,50,52),(0xb098d,50,53),(0xe12eb,50,54),(37509,51,54),(0xc8f1c,53,55),(0x43895,54,55),(0x3165e,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77,![20,2,-1,21,-4,-1,-5,20,-12,-9,-33,40,11]),(40003,![1,1,2,1,3,-2,-1,-4,-1,-2,0,0,4]),(811,![13,-1,-27,18,20,16,-25,-9,-16,-28,14,-2,-40]),(0x1ae92,![4,0,1,-2,-3,0,0,0,-4,0,3,-1,1]),(1957,![19,7,-22,-30,32,-10,16,-10,-23,40,-20,5,-15]),(0x1e76b,![1,0,-1,3,0,1,2,1,-1,0,-4,3,3]),(22474,![1,-1,0,-2,-4,1,1,4,-1,1,0,0,1]),(2533,![2,40,16,-14,-9,-5,12,-8,9,1,1,7,3]),(210,![14,-40,8,-22,-4,-16,34,-28,12,12,2,38,-19])]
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
theorem conclusion : AffineWireTree.Solves t3271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3271

namespace W113Vega13.C08.N3275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe27443ee7e7b259f0cc5b8,0x1020100111100,[.raw 2 0x1fdf55f 36 0x2c5361935193202ac3101af2d072b022a02ac240a2101aa200a0f01fa0c03db19012f02]⟩,⟨2,0x3f9e2942e4ad8bae27d54ca,0x1002100111100,[.raw 2 0x1fdf55f 8 0x136020204012f02]⟩,⟨2,0x4a4ec38cb3b3c7bdc6756ba,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013602]⟩,⟨2,0x5349ca25e2545badf4e576,0x1001200111000,[.raw 2 0x1f7f57f 27 0x136020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x111332d03e8e659b116e98c,0x1001200111010,[.raw 2 0x1f7f577 12 0x13602010401300224020206]⟩,⟨2,0x2613deb50f96414573b762,0x112011000111,[.raw 2 0x35f5fd5 8 0x12f020204013602]⟩,⟨2,0x177846116e0a0519e8f28bc,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x155dba22ffdbe5c434992a,0x120101010001,[.raw 2 0x37dddfd 30 0x1932012b012a19070536053505330a2f0f2d021d021a02180214020e1415]⟩,⟨2,0x2c912c9ea24e383584df438,0x110101001002,[.raw 2 0x35ddf7f 25 0x13402012b3222021d021a0c190a1802100a0e3c0228013715]⟩,⟨2,0x29ebb552778c367cb4a8d8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x30e786b43ce12f0119d0038,0x120100111100,[.raw 2 0x37df55f 25 0x1e33142d012b0c200a1d021a0a180210020d280b3715012e02]⟩,⟨2,0x1703b62f68fbeeca2f1c0dc,0x1001011210001,[.raw 2 0x1f75dfd 23 0x193519341930012b012a1e190a180a0f4b110133020104]⟩,⟨2,0x25f9899e5eaaf07c1dcc95e,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x1101656766bba96e6f20a70,0x1021011010011,[.raw 2 0x1f75df5 23 0x19321931192e012b01260a2114190a140a0d4b13013302]⟩,⟨2,0xb6b726767fe3885faab33c,0x120101011000,[.raw 2 0x37ddd7f 21 0x132023c31012a012946220a200a1a0a160e157811]⟩,⟨2,0xa0a86385b5e35e313ba3f2,0x110101021000,[.raw 2 0x35ddf7f 25 0x13202012b3222021d021a0c190a1802100a0e3c0228013715]⟩,⟨2,0xe9957359a27d581bbea764,0x110011200101,[.raw 2 0x35f5fdd 14 0x130022402230202080136020104]⟩,⟨2,0x4350d17c14d811ecf5c162,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3275.length) := [(0xbe839e1cb602e028b583dc8,1,18),(0x75a27c474b09c5b571f0998,1,19),(0xc0cbe8dea87bd4993b35da,1,41),(0xbe38c6df329dbfeee9f6a6c,11,13),(0x3806414f0c6fe4919a0dab0,11,16),(0x353ad436eb9512789d035b0,13,14),(0xd7263a98122e0375d8bd8a,13,45),(0x39c3343085679d928fa6d20,13,50),(0x3b4ec77c2aecb3a73ce6632,13,52),(0x2fe8e7802ce61c5007078bc,14,14),(0x1ab6085e9e8c020f60f6c88,14,26),(0x1626c70632a49693a31a924,14,35),(0x615d987283509cbacdd472,15,43),(0x56bb08d934e6bb88d740d46,15,51),(0xc438ad8a7e4610b6c2ea50,16,16),(0x6e2a6105d7aba67a399a970,16,26),(0x3cfba1538fc67b84b239afe,16,52),(0x2d18c7435cc981f47c7015c,17,19),(0x6d660c85038803d12ead40,17,29),(0x21ac685b2e2544d12bddba,17,43),(0x3ff4eaed9495da1ac95632e,17,51),(0x29b29d70cc7d400632ad992,17,53),(0x46972ea797560b60cf93152,17,54),(0x8e98564d6029012a2ca068,18,43),(0x8885d2a842a1b62e4c67a5e,18,50),(0x11b514d8839625a54e1947e,19,44),(0x14040c00acf8307d04ff304,19,50),(0x5cbeb2db22421a14095a33a,19,53),(0x30bf6ec198affd83f808a74,21,25),(0x87956b1cd6cb078c70e3f8,24,24),(0x84f901c34b9e68e57225c4,24,39),(0x1233621765b97ad8467144,24,42),(0x173347b364ef2699e987a8,24,43),(0x812d94d5b76a0e89d3860,24,49),(0x127f3315b087448b42aa68,24,51),(0x84d89ec87e9d754767b248,25,25),(0x224b0e9da0e7d2569483a7c,25,27),(0x2e2ca079f51fe75bf0dc664,25,29),(0x51345bec64f48e2e3bf9a0,25,43),(0x25f40e29fc6bad6e4651dd0,25,46),(0x847bc5f31745ca2d2ec531e,25,48),(0x1359588ae1c72c51db74b4c,26,36),(0x3ab422da4adedab4e5d428,26,43),(0x375971b05a840d9eb28c56,26,52),(0x20e7362b7ec0f68ee0d4fbc,27,30),(0xccd6be41264b6079ee291c0,27,36),(0x89180c2f1e226f458a8c792,27,48),(0x716ddedc2990a4dcc920838,27,51),(0x1209cb9f2038a08ad6da058,28,36),(0x76bcc39bba085a18b83e8c,29,30),(0x5bde0dfa2d8146872a3f848,29,50),(0xfa4be7686371779384fe77c,30,36),(0x1609aca28e3cf9a8a96d30,30,42),(0x7d81865d0bdc41496aa5d6,30,43),(0x57c6aac38e2e9081e4255cc,30,51),(0x16b5d217aa27dc747c69d2,31,39),(0x2abdc0deb4fd44e1e43eed2,31,52),(0x3187f2c2872939388ee0456,31,54),(0x397bbc87d2017089a4d3174,33,50),(0x7e301481b04fb6384a027b,38,45),(0x1ecc471f190d96fc06fbea3,38,51),(0x23421661c903e60e80689d3,38,54),(0xb489792d5007aa6cf8303,40,43),(0x608cd420d7f4b695f394c2,40,45),(0x99422f66b9250ffa5ed959,40,52),(0x6d5884e2317d0d1c12131,42,43),(0x3d3303e811de9d3a5420fd,42,47),(0xd749f8f0d7744e11a8cd0,42,51),(0x761011830b6d7cb4eefe7,43,43),(0x54cea70628a919044483c3,43,48),(0x10f8bf5e6ecca1e4f8e9caf,46,48),(0x16b2bd301a0b51f84a5b02f,47,48),(0xd6e81faac406ffcaf60a8a,48,48),(0x7d99eda62235616a6da25ad,53,54)]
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
theorem conclusion : AffineWireTree.Solves t3275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3275

namespace W113Vega13.C08.N3278
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3278.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2ff9d,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020135022404]⟩,⟨2,1224,0x110112000011,[.raw 2 0x35d7ff5 8 0x12f022404013502]⟩,⟨2,22806,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x5e4fa,0x110101001002,[.raw 2 0x35ddf7f 21 0x134020538053605330531021a0219041802130a11]⟩,⟨2,78088,0x120100111100,[.raw 2 0x37df55f 19 0x5380a330220021d021a0218020f0f0f012e02]⟩,⟨2,40611,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12e0205380a330220021d021a0218020f0f0f]⟩,⟨2,0x1ff07,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x23119,0x1020110101100,[.raw 2 0x1fd775f 55 0x193501963401fa33323001e12e02f72d072b062a062603f42401a018320c04d819143805370a350533053105300a2f061d021a02181e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3278.length) := [(1880,0,0),(3350,0,1),(3065,0,2),(3388,0,3),(2919,0,4),(3222,0,5),(3815,0,6),(3600,0,7),(3794,0,8),(3796,0,9),(3621,0,10),(3761,0,11),(2767,0,12),(2869,1,1),(1977,1,2),(3066,1,3),(3749,1,4),(4144,1,5),(3689,1,6),(2230,1,7),(3264,1,8),(3160,1,9),(3963,1,10),(4683,1,11),(2577,1,12),(0x3280c8,1,36),(0x2e3295,1,48),(87732,1,52),(0x341d65,1,56),(2388,2,2),(3425,2,3),(4291,2,4),(3009,2,5),(3622,2,6),(3657,2,7),(3582,2,8),(3572,2,9),(3008,2,10),(2624,2,11),(3936,2,12),(1805,3,3),(3524,3,4),(3648,3,5),(3143,3,6),(3870,3,7),(3195,3,8),(3151,3,9),(3693,3,10),(2661,3,11),(3673,3,12),(4721,3,43),(0x122c2e,3,51),(1974,4,4),(3615,4,5),(2898,4,6),(3601,4,7),(3120,4,8),(3259,4,9),(3391,4,10),(3289,4,11),(4090,4,12),(1454,5,5),(3923,5,6),(3002,5,7),(4000,5,8),(4058,5,9),(3411,5,10),(4197,5,11),(3017,5,12),(1309,6,6),(4455,6,7),(3095,6,8),(3051,6,9),(3642,6,10),(3424,6,11),(3390,6,12),(1397,7,7),(3868,7,8),(3884,7,9),(3007,7,10),(3363,7,11),(3965,7,12),(1554,8,8),(2999,8,9),(3558,8,10),(3268,8,11),(3601,8,12),(1461,9,9),(3544,9,10),(3202,9,11),(3581,9,12),(1761,10,10),(3794,10,11),(3574,10,12),(1979,11,11),(2342,11,12),(12286,11,43),(0x125436,11,49),(0x2328fa,11,51),(1609,12,12),(36160,12,43),(0xdcd18,12,45),(63258,14,25),(0x393a8,14,36),(7262,14,43),(8683,17,56),(0x989bc,19,36),(0x6fd5f,19,53),(0x3950e,19,54),(0x25588,22,36),(97131,24,25),(93508,24,49),(0xf6dea,24,51),(0x42aaf,24,52),(0xd0d04,24,56),(37347,25,29),(3219,25,42),(4416,25,43),(0x30926,25,48),(0x25689,25,51),(87890,27,52),(76516,28,36),(0x2dfac,29,36),(0x5415b,29,52),(77713,29,53),(20700,35,43),(0xb705b,35,49),(0xb6bc3,35,51),(0x1c3443,36,46),(0x210ed,36,47),(0x3d1aa6,36,51),(0x1ace02,36,52),(0xf451d,36,53),(0x7d454,36,55),(0x212101,36,56),(1775,43,45),(32497,43,48),(32000,43,50),(4512,43,52),(13681,43,53),(44160,43,56),(0xa4aed,44,56),(0x3436a,45,48),(0x89be9,45,51),(0x26456,45,55),(0xf4046,46,54),(0x8fcd9,47,52),(0x3d149,48,53),(0xb6f05,48,54),(0x2e8cb,49,50),(0x55815,49,52),(0x90edb,49,53),(0x12641c,49,54),(0x18d528,50,51),(0x128b3a,50,52),(0xfca13,51,52),(0xbfaf7,51,53),(0x17e0e4,51,54),(0x31e3d,52,52),(0xb1158,52,55),(16452,53,55),(0x94411,53,56),(0x62803,54,55),(0x1cadbd,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41790,![1,-1,-2,3,1,-2,-4,1,-2,-2,1,3,4]),(246,![13,-10,-17,27,7,-16,-40,15,-23,-22,8,26,37]),(356,![7,-37,11,-40,22,39,-13,8,-28,-37,3,-19,-9]),(768,![8,15,-37,28,-11,-2,-40,22,-5,-5,17,-2,6]),(1011,![10,-1,25,-9,-3,40,-18,-1,-31,-31,-6,-16,34]),(1150,![17,-40,8,-3,-21,-6,-2,30,5,5,-4,-13,-4]),(300,![15,9,5,11,-9,3,-16,-6,-4,-4,-10,27,40]),(1230,![7,1,13,-40,27,29,-11,-6,-14,-14,-14,17,-12]),(1350,![7,3,0,-3,-16,5,-33,40,-7,-7,9,-10,-8]),(102,![16,40,-39,-9,-25,5,10,-7,7,7,9,33,-30])]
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
theorem conclusion : AffineWireTree.Solves t3278 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3278

namespace W113Vega13.C08.N3280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x23f6339afd9c3e681ca10,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x2fabdb661188911871790,0x1000120111100,[.raw 2 0x1fdf55f 33 0x2933901fa367d347d3202932d062b012604a6240a1f6e1902c01806b917012f02]⟩,⟨2,0x6d066bc16021f2b016718,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012e02]⟩,⟨2,0x24b4994eadc85fda412c8,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013902]⟩,⟨2,0x4878c34d0c59cc625a170,0x111021000001,[.raw 2 0x357dffd 31 0x13002323919361932322d012b642402210a1f16193418021001fa01019b19]⟩,⟨2,0x42084f9fa99f396d12178,0x120101010001,[.raw 2 0x37dddfd 30 0x1932012b012a190705370a35053305310f2f142d021d0418021602141e15]⟩,⟨2,0xb3205b19e3ae500ce9ae8,0x110101001002,[.raw 2 0x35ddf7f 23 0x134020539053605310a22021d021a041902180a020f13]⟩,⟨2,0x1f581ca2a078be0682528,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x4c756b5ed2acbb29ca0e0,0x110201010001,[.raw 2 0x35fddfd 13 0x1932012b012a19070138020104]⟩,⟨2,0x3261334cfe8725066fa8,0x1021011010001,[.raw 2 0x1f75dfd 13 0x192e012b012619070133020104]⟩,⟨2,0x81c20d29b47dc09865a8,0x120100111100,[.raw 2 0x37df55f 27 0xa370a3628330a2d012b0c20061d021a0a180210060d3717012e02]⟩,⟨2,0x117d2e904ee93d057fdd8,0x110011000112,[.raw 2 0x35f5fd7 27 0x136020a380a3705350a340a330a2e012b02190218021402131417]⟩,⟨2,0x1bc708a1783bf07a4528,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x17692ffeaa77bd123c5f0,0x120100101100,[.raw 2 0x37df75f 23 0x1330219321931192e012b01260a2114190a140a0d4b13]⟩,⟨2,0x208570301a436d31d8760,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x29c9e2131e8921a35730,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3280.length) := [(0x4d33b671e86ced589cd8,1,40),(0xd1e9b076b813a990f530,1,41),(0x1f4ee65e44dd4491866,13,43),(0xd2ff9b4494e824b95a0d8,13,52),(0x5d05a1237016200f1a810,14,14),(0x766a3d7457de2e11e37d0,14,35),(0xc28f2bac4a52666b4edc,14,43),(0xad343a53352f270aa4cb8,14,54),(0x90d1a12cb8328e6149240,14,57),(0x287187eba52a66d434158,15,57),(0x5b8c80e08d64989fc670,16,43),(0x5ce692249095cc86007bc,16,55),(0xb4f566404a6f86b73c6d8,16,57),(0x90d1a12cb8328e6149240,17,51),(0x9eecb207f9050adea742c,17,55),(0x12fca69d3e3a32ec036a20,18,50),(0x44fc5b10943a01f4a69c,19,43),(0x3d60122eacf87b1c97930,19,50),(0xbea9666eb44a403619160,19,53),(0x6c38dab2f0b9e9deeba50,19,54),(0x5d705419431524e2d08a0,20,36),(0x168ba185ed48c241368c8,20,50),(0x23513e6e5c877e3f18868,20,52),(0x3c3ca04c56e2b0a1758f0,21,25),(0x50cfb504e5a65bc333088,21,53),(0x985d6621a79c0c4453770,22,45),(0x10c74df858c81e0431ef0,22,50),(0xfb590a240162bbcf2b760,22,52),(0x3c856e4bf4731612d8868,23,50),(0x68627f42f210763881d38,23,51),(0x30de6c69187937202dff0,24,25),(0x5052e46d1486a20d86490,25,25),(0x6b7e46775ad3a7b09faa0,25,29),(0xcb187d83f53340136570,25,42),(0xfa1b5a2fca1f2e03f5cc,25,43),(0xf934206faa430499caf78,25,49),(0x7c760ec8b5a695be506c0,25,53),(0xaf6db1d8856eefe0847f8,26,48),(0x34d4d0f45dc7d3048770,26,51),(0x1e93587a5097a08ae66d0,26,55),(0x39dcb4e9c7e8ba0b82200,29,30),(0x3ebb9d73d322fc2562700,29,31),(0x430e63635bf8f83a87150,29,57),(0xdd25bc10944d93665950,30,52),(0x58b8b52605792b714ac10,30,56),(0x74e41e9d3426f135faf28,31,48),(0x1b2c346c7c00c905b66d8,31,50),(0xbcf29a5b44b9629ca7b00,31,51),(0x6e87cc4ff9d750f526460,31,55),(0x1b464105b8637623b66e50,32,36),(0xefc1eb9cbb59f8f76dc,32,43),(0xf783c4bba8ad0387c210,33,51),(0x105189555e7b7df83ad730,33,52),(0x48235e96edb7d5a06e466,35,43),(0x16464d2650c4f67e1c7078,36,39),(0x221693db685e6a17141f0,36,41),(0xaccb2bb3a8f3f6c32f54,38,51),(0x1601536f480b34d672460,38,52),(0x3c2b47fb2acc1bff0f5,41,43),(0x1fa99020f685202e1c2c,41,56),(0x2f5357705d74e6732c2b0,42,51),(0x290cb0f68a94800ae5584,42,53),(0x147f206d5ae30dcf403bc,42,54),(0x7010aa8dba6352ba774,42,57),(0x8741d68ced97828633b,43,43),(0xc8abc54ee2f0020a26c1,43,50),(0x10b16cfe3e8a80edb7ecb,43,52),(0x220019962a6ca615efb4,43,54),(0x36326b21a9ff756424874,43,57),(0x1de1946c58121ca10229d4,45,45),(0x85f807683a3c2ae3180d4,45,53),(0x24cf62a858fdc7ddc5e54,47,48),(0x790fd059337c30564734,48,48),(0x53cfc26fd439dfd91d7dc,53,53),(0x34bf69836a5d5667d6158,55,55),(0x6c178d9d4a607570cf2c6,55,57)]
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
theorem conclusion : AffineWireTree.Solves t3280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3280

namespace W113Vega13.C08.N3281
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3281.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x8478e9b2c0bbff6b6030c0,0x12011000011,[.raw 2 0x3df5ff5 24 0x139024b374633032b021b1c1802162011020f1c0e019613]⟩,⟨2,0xa6a7ced56c0fb58320d8,0x21011000011,[.raw 2 0x3f75ff5 27 0x139022d352d3332323231022b02200216141302111410140f6417]⟩,⟨2,0x12745fa8a5fb0ac11adf50,0x11012000011,[.raw 2 0x3d77ff5 10 0x1390201350224020b06]⟩,⟨2,0x447a7cba4eddf661a57a60,0x120101010001,[.raw 2 0x37dddfd 32 0x1932012b012a19071e391e371e351e331e311e2f3c2d01260a1a02180a147317]⟩,⟨2,0x19bc9ece98dfe350b05938,0x110011000112,[.raw 2 0x35f5fd7 27 0x136020a380a3705350a340a330a2e012b02190218021402131417]⟩,⟨2,0x154cbe46d76fe86671afc8,0x120101011000,[.raw 2 0x37ddd7f 21 0x132023c31012a012946220a200a1a0a160e157811]⟩,⟨2,0x13166f09a319597185d698,0x10211000011,[.raw 2 0x3df5ff5 26 0x1390224044b374633032b021b1c1802162011020f1c0e019613]⟩,⟨2,0x402b9b0df551ec64504770,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x3c1f9191c677265b8b6300,0x1120100111100,[.raw 2 0x17df55f 27 0x2d352d3332323231022b02200216141302111410140f6417013902]⟩,⟨2,0x8e0c81198c75caa7a0b78,0x1001011210001,[.raw 2 0x1f75dfd 25 0x1938193519341930022b012a012628190a0f64130133020104]⟩,⟨2,0x684105e4708be6f237f7d0,0x110101001002,[.raw 2 0x35ddf7f 33 0x13402019637019636019631062b012a01fa220a200a1a6e193c1803f40203a917]⟩,⟨2,0x2a859c169fedadcbb44c40,0x120100111100,[.raw 2 0x37df55f 27 0xa370a3628330a2d012b0c20061d021a0a180210060d3717012e02]⟩,⟨2,0x1b4e0f0dac921ee4a9f1b0,0x1001100111002,[.raw 2 0x1f5f57f 27 0xa380a3705350a340a330a2e012b02190218021402131417013602]⟩,⟨2,0x9e2814b4dee1b615e7b0,0x110201010001,[.raw 2 0x35fddfd 13 0x1932012b012a19070138020104]⟩,⟨2,0x10980d190b9bb295188fb8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x16717c221c80bc28f4a4a0,0x1100100111102,[.raw 2 0x17df55f 27 0xa3805370a36053505340533012b0213021104100a0c0f17013902]⟩,⟨2,0x67199d4c57fc3ff15f448,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x193e8764eedd8eee2f5f98,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x7253359e97aeb59b2dcb8,0x110100201110,[.raw 2 0x35dff57 25 0x1330201041938193519341930022b012a012628190a0f6413]⟩,⟨2,0x663781fd694c32812b5f8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3281.length) := [(0xd79feab6eed8841e9ccd8,1,38),(0x4fff83a0b209a183a9e4b8,1,42),(0x18d5d0925e4fe242e19ac,13,43),(0xae7f393367acfa692f2ca0,13,52),(0x9e01cab97658a2bb4c8ac8,13,55),(0x9d281e52c717cadbc9ed0,14,14),(0x16997224d99b02fde20ac0,14,26),(0x13d8c2c49f0a99196c66080,14,54),(0x2f453e5f6fb025622588,15,43),(0x492e87e9d00f26bb002fd0,16,24),(0x1b95a7d8eb624b61393c0c,16,43),(0xbcdcc71ffa7b37794d1870,16,55),(0x403a1801fef8a30a2379e8,16,56),(0xde34cae4841e4e0a17a10,17,43),(0x234e1b74552d0156d3f1c8,17,51),(0x6a39b207a27a459340f580,17,54),(0x5156295dea69d53524c808,17,55),(0x59b783c8b3608178c90f4,18,43),(0x95a1881d9fe796a94c4b0,18,50),(0x2a4b603b43cc32bc98ba10,19,25),(0x27fdc673df8d0e8186158,19,50),(0x1d8cd35ebb03cac6805f3a0,19,53),(0x26a6946043e9df70a51830,20,25),(0xfd7a966a804d2e2bf2a288,20,52),(0x8b2142867a04ac30011410,21,36),(0x108a027933a86aceade118,22,45),(0x22b55e8dcc67973ee6d318,22,50),(0x36ef76258eee47b5c93998,22,52),(0x1ff1589f30e7cfc85d8dd8,24,51),(0x9cf832226fa2df3f8e74a0,24,55),(0x875b4d4fe2b73ca57beac0,25,29),(0x118e7cece82a3492d48e4b0,25,36),(0xc95003d5cd19ddd45a98,25,42),(0xf02c86bc23cca825932c0,25,43),(0x637c7e407ae715709255f0,25,49),(0x5bff933f2dadb7694ccb40,25,51),(0x9b95e164cfd5d747b167c,26,43),(0x3bfb0266a7c76c6598d3a8,27,51),(0x30af631c3b63d8e340ae10,28,36),(0x919f47906c1909ab68f810,29,36),(0xfe020a5d33f105899d4e20,29,50),(0xfabcbd761618c5f1bf1c70,29,54),(0x423d00f889f47d54c4a18,30,43),(0xbc0dc7b43088ad482df038,30,51),(0x1e11eca1c93168a443e048,31,52),(0x170bcc41da9733a67c621d0,31,55),(0x1f0994e6b7f403986881fc0,32,36),(0x2e27dbb9ce1e5b1fc74a28,33,50),(0x1f7fc3b7e2c172f7c5548,33,51),(0xc383a2dd402c0e700fb380,33,52),(0x1dd78cdc046c9b05a90e4c,35,43),(0x7b10bc41acc728b2bbe30,36,41),(0x1dedbde6e2b5580f3fa9f8,38,51),(0x24796f294b7dfa3615f88,40,52),(0x7427fc63314f8100a0e94,42,53),(0x14df7380ffc98bdcc3f39,43,43),(0x1c65e29edfea84d1be5e3c,43,48),(0x1a9247b5e1dc1f24d2e73a,43,50),(0x530c85f3aa82a01eed304,43,54),(0xbab44bb451c1aa8d90b180,44,55),(0x23a9faf764f47d427f9fa53,45,45),(0x190977a22e57498ed8ed6d0,45,46),(0x12a9b5ced62ceeb5c4f04e,45,53),(0x76ec523248682f743c797c,46,52),(0x957ab1e443e340e743f080,48,49),(0x34ef0732030a89b79e20cc,48,55),(0x201f25e66424ab50c7e84bc,48,56),(0x1a2a40ef3d1d42e6a182bd8,49,54),(0x13c95c23964be35d2a2b92c,50,52),(0x1c6b0e92c38ef36d0b2b0bb,53,53),(0xbd2f1764a8f0a7e32a0728,55,55),(0x1aff073191eac6adf8f8561,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3281 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3281

namespace W113Vega13.C08.N3283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6fc7625da13b1c1fb036,0x111021000001,[.raw 2 0x357dffd 33 0x130023c38053714361932322d012b052764240c1f16193418020d01960101a01b]⟩,⟨2,0x5ceb9caade6b998a36ba2,0x111021000011,[.raw 2 0x357dff5 23 0x12f023238323714341932012b12192618021714106413]⟩,⟨2,0x2de23919f1a4b50b7bea8,0x11011020001,[.raw 2 0x3d75ffd 35 0x1fa377d3501fa3202ac3001c82f01af2d122b0326781d64197818501404f119013802]⟩,⟨2,0x83f6b255822ef9c19acce,0x1000120111100,[.raw 2 0x1fdf55f 23 0x3238323714341932012b12192618021714106413012f02]⟩,⟨2,0x2d7cce5b14d80beaa28c6,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,0x2fcf61d82ccbea440c14c,0x10012000111,[.raw 2 0x3df7fd5 10 0x137020104012c020c04]⟩,⟨2,0x24dc0a5bf57d9b6859b72,0x11011200001,[.raw 2 0x3d75ffd 29 0x23370a350f344133053237300a2c012b041d021c281916145019013802]⟩,⟨2,0x12145c97c332fa112ef60,0x1100100111210,[.raw 2 0x17df577 10 0x1380201370131012c06]⟩,⟨2,0x3431f57086fcd4243a08c,0x100102111100,[.raw 2 0x37df55f 10 0x1380137012c06012e02]⟩,⟨2,0x59e8b235e4f599a94a20c,0x121101010001,[.raw 2 0x375ddfd 32 0xa3564340a332d313730082b042a08267c1d0e1c161804120e1103901b012d02]⟩,⟨2,0x359e5b44ed5f1f2c9874,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe4e817c98e1a83fc523d2,0x110101001002,[.raw 2 0x35ddf7f 25 0x13402193819361931012b012a32230a1d0a1a0a1914184b15]⟩,⟨2,0x7e35e8e45c417f0701d6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2b03fa45fe6df1015ad2,0x1001011210001,[.raw 2 0x1f75dfd 32 0x64371930042b022a0328042664237819281828120a0e320c0390190133020104]⟩,⟨2,0x7aa17dab52ecf6e104f6c,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2d90c23b9410b3b888c80,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3283.length) := [(0x3c218ccee17a65fc8e1bc,1,42),(0x76eb3fe3a16d89b515a8,12,43),(0x656c2d9a9f188c04834a0,13,52),(0x874d38acbb2df39d1233e,13,56),(0x2ebf9d9d04bdda6d07840,14,14),(0x50dbfd73457ee3f811420,14,35),(0x94c20c2fe927dd82dce2a,14,47),(0xb87625cb5d1fa9aaa13ce,14,48),(0x308d39ebd19a88f5717aa,14,54),(0x47908a22a1ddbd7701fb6,14,56),(0x1315648dd575a0ac3ab30,16,16),(0x65833327854b1d94e2ee,16,43),(0x2283cb1656bb2a71e1622c,16,45),(0x886aacbe467c7b881b290,17,51),(0x46731611168f358bf9064,19,44),(0x4794cef23b1a7c43e04e,19,50),(0xec1ee2dd0e14232d29494,19,53),(0x4ba056fb50598aa7f7570,19,56),(0xce8dc662f451cc96baa7a,20,50),(0xa9bfa7122942d0b009f8c,20,52),(0xa75e45164c278add6da32,20,55),(0x15b9a1d20189ff79a67d94,21,55),(0xd8094e5d0ad0219dfb4a6,23,51),(0x6c3256ba3362834b79ff4,24,24),(0xb5fb7deccce57cd3d41d8,24,25),(0x40c2111faaa7fbca5e1f4,24,29),(0xf25367c2a45c5dff50248,24,36),(0x9aedb197d7bec54be1018,24,39),(0x104a9578f54cdfcc15314,24,43),(0x126081ddb210ff9a63b2ec,24,50),(0xdb6ffc0bd9f4bd29fd170,25,25),(0x92db71a862b6d2c97aad8,25,29),(0xb22e696ae33f0f262976,25,42),(0x52913c1947dfcb54883e,25,43),(0xee5e5148ae06de117776e,25,49),(0x81c942745503dff06c630,26,48),(0x8ba49b3563763a5c4b9a8,26,51),(0x132534c3bbf7bebf2ee00c,26,52),(0x1278da9f2ab767e84b3ac,28,51),(0x1b083929ddf508df75493c,29,36),(0x84982a74aa381ad64035a,29,44),(0x3e050e24860f3d66e2528,29,52),(0xb497262b09b0c446cd638,29,55),(0xb120dc2cfaf588883834c,29,56),(0xa60fe5448f1d8cb84cc80,30,51),(0x260fb284a85257da10466,30,52),(0xe4956586e50c526d1d4e4,31,51),(0xc471fe69f8480eac59c,31,52),(0x17ad6e071ed7bb454e080,32,36),(0x11fb32b569b5908ef070ca,33,50),(0x54b2ece4719b7ab1f43a,35,42),(0x4177450687320d860d2ea,35,43),(0x3e9adfe9934e75155f7ba2,36,50),(0xe13cfa8317d7566991e6,38,51),(0x311762df0d5d46a82da3,38,52),(0x13246667625639781bb1,38,55),(0x1cd46713da7b17a6fc655,40,52),(0x224d813e1a1f0b73f6351,41,50),(0x16b7b969a721c970b4183,41,55),(0xe6b9db53900c729da993,42,44),(0xa9703802ca6d11084060,42,50),(0x144a34ed744baf7a9ab4a,42,51),(0x2994b79b092ecb5012cd7,42,55),(0x2c54884b59a2f6bdd36d0,42,56),(0x1005309192f17d8957f7,43,43),(0x23775d46c868319e088e2,43,45),(0x3853c2c1eec9a5a63ad08,43,48),(0x1daa35d8cf642c678293b,43,50),(0x2207b822f95b6db8e4055,43,55),(0x4ace12e1fdefb4f7dcf49,43,56),(0xb83d60fc0353ed6110083,47,48),(0x1f6f5d75af3f3ba5bbc520,47,52),(0x202fad3ae6b3858632365,48,49),(0x473fd5ac792e56a63c7bae,50,52),(0x73d488f5c4cf1e56c44bc,53,53),(0x5bbc1643c84a89157e121,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3283

namespace W113Vega13.C08.N3284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,63610,0x21011000011,[.raw 2 0x3f75ff5 27 0x13802010405342d3328322d31372d022b041d12131611160f6415]⟩,⟨2,75007,0x11012000001,[.raw 2 0x3d77ffd 12 0x1380201350224020b020108]⟩,⟨2,57455,0x11012000011,[.raw 2 0x3d77ff5 12 0x13802010401350224020b06]⟩,⟨2,5766,0x10012000101,[.raw 2 0x3df7fdd 10 0x13702012c020c020106]⟩,⟨2,0x2401f,0x10012000111,[.raw 2 0x3df7fd5 10 0x137020104012c020c04]⟩,⟨2,46172,0x120101010001,[.raw 2 0x37dddfd 15 0x1932012b012a19070131012d012c06]⟩,⟨2,89398,0x1100102111100,[.raw 2 0x17df55f 12 0x1350224020b060138020104]⟩,⟨2,0x1e5e2,0x1120100111100,[.raw 2 0x17df55f 27 0x5342d3328322d31372d022b041d12131611160f64150138020104]⟩,⟨2,69355,0x121101010001,[.raw 2 0x375ddfd 34 0x7d380196347d337d311930152b062a192602c01d281b0a185a120a11089a1b012d02]⟩,⟨2,0x25006,0x110101001002,[.raw 2 0x35ddf7f 25 0x134021e361931052d012b3223021d021a16180c1328013715]⟩,⟨2,0x19182,0x1001011210001,[.raw 2 0x1f75dfd 32 0x64371930042b022a0328042664237819281828120a0e320c0390190133020104]⟩,⟨2,67020,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3284.length) := [(2370,0,0),(4165,0,1),(4537,0,2),(3897,0,3),(5011,0,4),(4424,0,5),(4672,0,6),(3760,0,7),(3892,0,8),(3749,0,9),(4147,0,10),(4137,0,11),(4709,0,12),(2191,1,1),(4392,1,2),(4390,1,3),(4167,1,4),(4386,1,5),(4353,1,6),(4372,1,7),(4408,1,8),(4361,1,9),(4408,1,10),(0x375f9e,1,11),(4384,1,12),(0x63b01,1,13),(0x564e0,1,15),(0x8939b,1,16),(0x5f6a6,1,18),(36619,1,19),(0x1a3e40,1,36),(83375,1,37),(0x13e013,1,50),(0x6ab88,1,52),(0x162709,1,54),(1804,2,2),(5192,2,3),(3905,2,4),(4066,2,5),(3679,2,6),(4918,2,7),(4630,2,8),(5227,2,9),(4386,2,10),(4420,2,11),(3927,2,12),(1834,3,3),(4451,3,4),(4828,3,5),(5423,3,6),(3204,3,7),(3910,3,8),(3233,3,9),(4354,3,10),(4356,3,11),(5383,3,12),(0xb83f6,3,51),(2419,4,4),(4072,4,5),(3953,4,6),(4428,4,7),(4228,4,8),(4518,4,9),(4163,4,10),(4150,4,11),(3987,4,12),(2181,5,5),(4336,5,6),(4130,5,7),(4280,5,8),(4491,5,9),(4393,5,10),(4435,5,11),(4655,5,12),(2125,6,6),(3952,6,7),(4240,6,8),(4791,6,9),(4369,6,10),(4451,6,11),(4879,6,12),(2801,7,7),(4865,7,8),(4434,7,9),(4421,7,10),(4303,7,11),(2997,7,12),(2311,8,8),(4392,8,9),(4413,8,10),(4362,8,11),(3832,8,12),(1867,9,9),(4382,9,10),(4330,9,11),(4129,9,12),(2188,10,10),(4377,10,11),(4360,10,12),(0x10b8f6,11,11),(0x495438,11,12),(60811,11,16),(0x2fde7,11,24),(0x430861,11,49),(0x264c71,11,50),(0x5b33a7,11,51),(2936,12,12),(0x6f71e3,12,36),(0x1eb56,12,43),(0x154d1b,12,44),(0x3d5886,12,45),(0xa0b21,12,50),(0x38198f,12,53),(14531,15,43),(20581,16,16),(64005,16,24),(23761,16,43),(0x1926f,16,50),(0x4a283,16,52),(5063,17,43),(0x456d5,17,50),(31899,18,43),(0x800dd,19,36),(214,19,43),(0x60ca5,19,44),(0x2b453,19,50),(0x92ec2,19,53),(0x26c36,24,35),(0x49ea6,24,45),(0x334b1,24,50),(91014,24,51),(0xbacd5,24,52),(2825,25,29),(14187,25,43),(0x1a5f8,25,51),(0x9070b,29,36),(34190,29,52),(0x188d6,34,52),(0x1bf0a0,35,36),(46309,35,43),(0xa7a41,35,49),(16369,36,43),(0x70f6c,36,45),(0x183c24,36,46),(0xaed6c,36,49),(0x60f85b,36,51),(43142,36,53),(0x39efb,36,55),(711,43,43),(65910,43,50),(30620,43,54),(0x6fddc,44,51),(0x1c8017,45,51),(0x1d5fd4,47,52),(0x4cbf4,49,55),(0x910b7,50,51),(0x17247f,50,52),(0x1d1a4d,51,53),(0x2a516,51,54),(91744,52,52),(0x2818e,52,56),(0x61351,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(474,![17,0,-33,40,-12,-9,-23,11,5,31,0,2,-5]),(86674,![1,0,-1,2,0,1,2,-4,-2,-1,0,0,4]),(732,![10,0,-8,23,-4,9,16,-37,-15,-9,-1,2,40]),(28371,![2,0,4,0,-2,-3,3,-3,-3,4,0,1,-3]),(93436,![3,0,1,-3,-2,1,-2,4,-3,2,-2,1,4])]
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
theorem conclusion : AffineWireTree.Solves t3284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3284

namespace W113Vega13.C08.N3286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x28365,0x110101001102,[.raw 2 0x35ddf5f 30 0x13402020432360535022b7822041a2c1916180213040d5a0b640101af17]⟩,⟨2,0x26f04,0x110101001012,[.raw 2 0x35ddf77 23 0x1340201040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x2c712,0x1001010210011,[.raw 2 0x1f77df5 30 0x32360535022b7822041a2c1916180213040d5a0b640101af170133020604]⟩,⟨2,838,0x110101021100,[.raw 2 0x35ddf5f 30 0x13202020432360535022b7822041a2c1916180213040d5a0b640101af17]⟩,⟨2,64240,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x308ad,0x1012010000011,[.raw 2 0x1df7ff5 8 0x13602012c020204]⟩,⟨2,36085,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,30308,0x120101111100,[.raw 2 0x37dd55f 26 0x12a0129012803261e2166200a1e141a0a160a13029815013602]⟩,⟨2,66975,0x102101111100,[.raw 2 0x37dd55f 8 0x12c020204013602]⟩,⟨2,39172,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,25918,0x120100111100,[.raw 2 0x37df55f 25 0x1e33142d012b0c200a1d021a0a180210020d280b3715012e02]⟩,⟨2,31401,0x1021010000011,[.raw 2 0x1f77ff5 26 0x13602012a0129012803261e2166200a1e141a0a160a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3286.length) := [(19825,0,0),(38834,0,1),(38529,0,2),(39009,0,3),(39293,0,4),(38226,0,5),(38448,0,6),(38646,0,7),(38354,0,8),(38774,0,9),(38386,0,10),(38747,0,11),(38588,0,12),(0x1d48a,0,50),(19406,1,1),(38671,1,2),(39050,1,3),(38648,1,4),(38595,1,5),(38640,1,6),(38714,1,7),(38693,1,8),(38842,1,9),(38496,1,10),(0xa9e5b,1,11),(0x16d39c,1,12),(43355,1,14),(0x8388a,1,17),(0x1c5fe9,1,52),(19389,2,2),(38706,2,3),(38578,2,4),(38797,2,5),(38723,2,6),(38721,2,7),(38795,2,8),(38719,2,9),(38755,2,10),(38725,2,11),(38755,2,12),(0x63ea2,2,51),(20088,3,3),(38367,3,4),(38246,3,5),(38374,3,6),(38840,3,7),(38599,3,8),(39264,3,9),(38219,3,10),(39410,3,11),(38658,3,12),(0x11a3af,3,17),(0x20541,3,24),(0x1ec96c,3,53),(19584,4,4),(38523,4,5),(38651,4,6),(38641,4,7),(38470,4,8),(38588,4,9),(38761,4,10),(38545,4,11),(38608,4,12),(19519,5,5),(38890,5,6),(38738,5,7),(38871,5,8),(38565,5,9),(38976,5,10),(38532,5,11),(38781,5,12),(19422,6,6),(38676,6,7),(38822,6,8),(38608,6,9),(38870,6,10),(38566,6,11),(38734,6,12),(0xe1766,6,53),(19345,7,7),(38754,7,8),(38726,7,9),(38630,7,10),(38749,7,11),(38716,7,12),(19434,8,8),(38711,8,9),(38852,8,10),(38706,8,11),(38797,8,12),(0x498fe,8,50),(19444,9,9),(38506,9,10),(38962,9,11),(38700,9,12),(19452,10,10),(38485,10,11),(38734,10,12),(0x3bdcc3,11,11),(0x6aaac,11,12),(0x33a2b,11,17),(0x9ddb2,11,24),(19378,12,12),(27460,12,43),(10512,13,43),(80183,14,31),(73048,14,39),(2719,14,43),(58213,14,51),(0x273a2,17,25),(4424,17,43),(0x20708,17,52),(0x27c2f,17,53),(2965,18,43),(75789,19,50),(90382,19,53),(22661,20,53),(32244,21,50),(7090,22,43),(0x2ea32,22,53),(44685,22,54),(0x26470,23,50),(20325,24,24),(97616,24,45),(6166,24,48),(0xb98f0,24,51),(0xa7844,24,52),(0x2faeb,25,25),(0x7c51a,25,53),(0x79925,25,54),(588,26,43),(0x1abd7,26,54),(91125,27,50),(2149,28,50),(76379,29,48),(85264,31,50),(0x4f08f,31,51),(50769,32,48),(6013,33,43),(0x3cd12,33,53),(0x3b3a8,33,54),(97967,35,43),(0xeb489,36,47),(0x298cb,39,50),(0x4bd05,39,53),(32298,42,48),(1034,43,43),(14716,43,50),(38482,43,51),(49235,43,54),(27389,44,53),(0x13812f,45,51),(0x3d1d4,45,53),(0x1aa9e2,45,54),(0x49a28,47,51),(0x16f70e,47,54),(0x1a337,48,49),(51864,48,51),(0xa4dec,50,51),(0x199f40,50,52),(0xf6b26,52,53),(0x51e48,52,54),(0x5fe89,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1573,![14,10,-1,40,-4,-15,-10,2,-5,14,-16,18,-2]),(78707,![2,0,3,-2,0,-3,2,0,4,1,-3,1,4]),(5831,![1,-2,4,1,-1,1,-4,2,-1,-2,0,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t3286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3286

namespace W113Vega13.C08.N3287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2ca37,0x120100111100,[.raw 2 0x37df55f 25 0x1e33142d012b0c200a1d021a0a180210020d280b3715012e02]⟩,⟨2,0x1bbdb,0x100102111100,[.raw 2 0x37df55f 6 0x13602012e02]⟩,⟨2,81315,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x5d532,0x110101001002,[.raw 2 0x35ddf7f 25 0x13402012b3222021d021a0c190a1802100a0e3c0228013715]⟩,⟨2,0x257b2,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12e02013602]⟩,⟨2,1864,0x1001011210001,[.raw 2 0x1f75dfd 25 0x19341930192d022b012a01261e190a180a114b130133020104]⟩,⟨2,84575,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3287.length) := [(5047,0,0),(9737,0,1),(9599,0,2),(10035,0,3),(10862,0,4),(9889,0,5),(9236,0,6),(9821,0,7),(9979,0,8),(9742,0,9),(9936,0,10),(9388,0,11),(9688,0,12),(4980,1,1),(10041,1,2),(10019,1,3),(9781,1,4),(9988,1,5),(9973,1,6),(9984,1,7),(9979,1,8),(9993,1,9),(10002,1,10),(0x288ea2,1,11),(10013,1,12),(0x264f8,1,13),(82308,1,14),(97402,1,19),(0xa42e9,1,25),(0x1e301,1,37),(0x5d9fd,1,45),(0x4a8053,1,50),(0x13241c,1,52),(0x387d6,1,54),(4556,2,2),(9465,2,3),(9675,2,4),(10466,2,5),(10275,2,6),(10536,2,7),(10552,2,8),(10235,2,9),(9485,2,10),(9299,2,11),(10241,2,12),(0x15d041,2,35),(4730,3,3),(9982,3,4),(10004,3,5),(10254,3,6),(10364,3,7),(10054,3,8),(10442,3,9),(9421,3,10),(10060,3,11),(10268,3,12),(0x639ab,3,17),(0x7c181,3,50),(0x2127aa,3,51),(0x105a44,3,53),(4936,4,4),(9700,4,5),(10642,4,6),(9513,4,7),(10278,4,8),(9362,4,9),(9690,4,10),(9218,4,11),(9892,4,12),(4161,5,5),(10891,5,6),(10201,5,7),(10145,5,8),(10349,5,9),(9911,5,10),(11097,5,11),(11272,5,12),(4098,6,6),(9845,6,7),(9241,6,8),(9734,6,9),(10632,6,10),(9956,6,11),(8896,6,12),(4817,7,7),(9675,7,8),(9571,7,9),(10365,7,10),(10155,7,11),(9553,7,12),(4544,8,8),(10105,8,9),(10251,8,10),(10789,8,11),(9402,8,12),(4867,9,9),(10354,9,10),(9650,9,11),(9492,9,12),(0x1c3ac8,9,50),(4735,10,10),(9918,10,11),(10478,10,12),(4285,11,11),(9606,11,12),(0x769e4,11,24),(4320,12,12),(35353,12,43),(0x440c1,12,50),(1274,13,43),(0x31568,13,53),(57081,14,14),(3445,14,43),(17044,14,52),(1847,16,43),(7917,17,43),(67776,17,45),(53843,17,50),(0x3d54a,18,53),(63214,19,24),(15780,19,31),(1198,19,43),(95940,19,50),(0x23a36,19,54),(0x24dcf,20,53),(0x7ab93,24,35),(0xbd397,24,50),(0x334b3,24,51),(0x6e510,24,52),(63048,24,53),(99392,25,29),(16477,25,43),(82790,25,51),(0x19035,25,54),(0x1a98c,27,35),(0x69b7a,29,35),(60730,29,45),(0x22bdf,29,52),(95972,29,53),(0xb95f3,29,54),(11609,31,51),(0x437c0,33,53),(0x113c10,34,54),(0x8c93f,35,36),(0x1db41,35,43),(0x4e1fc,35,49),(0x81119,36,47),(18035,38,53),(0x104aeb,39,51),(698,43,43),(7068,43,45),(48262,43,50),(54707,43,51),(51113,44,50),(0x1df3c,44,54),(0xc119f,45,51),(0x9ff2a,46,53),(39667,47,52),(0x190d1,48,51),(0x19bab3,49,53),(0x426af,50,51),(0x2f0286,50,52),(0x8d65f,50,53),(0x208ea1,51,54),(0x108ddd,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x27757,![1,0,-1,4,-1,-1,-2,0,0,1,-1,2,2]),(16,![12,0,-14,40,-8,-13,-21,0,-2,13,-12,23,23]),(14524,![2,0,2,-2,-3,-3,4,-2,1,2,0,1,1]),(1348,![19,0,17,-17,-27,-30,40,-23,8,25,3,14,13]),(468,![17,0,31,3,8,6,-15,-22,-40,-5,13,31,-28]),(573,![8,0,-24,36,-13,-8,-23,-11,29,40,-16,-1,2]),(631,![17,0,-3,4,-40,18,34,-16,18,-17,-3,-31,-11]),(124,![14,0,8,-9,-11,-40,39,1,5,14,-9,25,32]),(388,![21,0,-37,-40,18,21,10,17,-6,19,-34,-10,-1])]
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
theorem conclusion : AffineWireTree.Solves t3287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3287

namespace W113Vega13.C08.N3290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1804151f5ee3f49c0,0x110101001201,[.raw 2 0x35ddf7d 6 0x13502013402]⟩,⟨2,0x106f352ed3ecd948a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x20f02502d58c7f280,0x120100111100,[.raw 2 0x37df55f 22 0x193469331932012b1620161d161a160f01a011012e02]⟩,⟨2,0xf8ee564da437ab14,0x110101020001,[.raw 2 0x35ddffd 13 0x1932012b012a19070134020304]⟩,⟨2,0x4ddf4a90a53f63ac,0x110101021001,[.raw 2 0x35ddf7d 27 0x3235019632322e062b01280a21141f141c14121410029315013402]⟩,⟨2,0x1311f35ba1df1328,0x1001010121110,[.raw 2 0x1f77757 13 0x1340203041932012b012a1907]⟩,⟨2,0x16d4c4cd576ffa2f4,0x110120001110,[.raw 2 0x35dff57 21 0x13602193519331930012b012628190a18320c4b11]⟩,⟨2,0x86214daf9230146,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x14462aab1db284c,0x1021001110001,[.raw 2 0x1f7d5fd 27 0x193401af33193201af2e192d062b01260a1d281928116415013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3290.length) := [(0x2545f1dd0c3a32f458,1,11),(0x6cee59f279a6b6108,1,14),(0xd313db8f0234158,1,19),(0x8cea41837c2f0f9b4,1,48),(0x5bdff934d85c61e88,1,52),(0x1993789840b74318d0,2,36),(0x2dcfac58ea1c031638,3,11),(0x2067f9f9929670ae0,3,24),(0x9fff4a362283ecf20,6,25),(0x7780ecc9c58aea4a8,11,17),(0x2c3245165d9e29e4,11,43),(0xfa355a012b496ac20,11,54),(0x1c12cb4b923139b0,13,43),(0x286c84d2fd67bed10,13,54),(0x819f6fc93b363028,14,14),(0x6dc9bfb31e03428,14,43),(0x2b929372bf4f74b80,14,46),(0x2dbb552b24d7edd54,14,53),(0x4dc934de9e540070,17,17),(0x14941853b1a32976,18,43),(0x1104b7384b1705624,18,54),(0x27545229b7198c858,19,50),(0x203093d3abc659928,19,52),(0x6401d7ec1df80b78,20,35),(0x12761033c1aaef0c8,20,51),(0x14c8cf21a33a66264,21,51),(0x7f5c8ac604f9c500,22,51),(0x3db68e6dda8fb8b0,23,35),(0x3305c4eef9dbb7068,23,50),(0x5f151f08b35719f4,23,51),(0xb1bb996ed553e830,24,24),(0x4376b695f0bc20068,24,35),(0xc2e8501993588678,24,45),(0xcad1ea93c2de2884,24,50),(0x236accb75b97d5160,24,54),(0x2f41e0d192506b778,25,39),(0xd28d5d3ae6e4b34c,25,45),(0xd2a472e6e414bdf0,25,52),(0xaae2364c6afee7e,26,43),(0x141895d37153fec4,26,54),(0x43771a1062f9ee2a,27,51),(0x6fb7774781bf7e5a,28,51),(0x179c4489290cbc4c4,29,50),(0x7a57cbe0a42b8ce8,29,54),(0x56113d859c42385e6,30,51),(0x2e7acac37215dd414,31,50),(0x6005b74d789cef108,33,36),(0x4bba6c662f36b76,33,43),(0x692c9f271ffb0e0b6,33,51),(0x1be90ce9aee380cf4,34,54),(0x2d5a52a3957c1bfa0,35,36),(0x17845d6d19824e514,35,39),(0x18e758d20ff71a8ba,35,43),(0x6af5fddf93640eb38,36,49),(0x4c453fc3628e56858,36,50),(0x4e0aefc1610fd9d08,36,53),(0x4a6d1110a5e1bae1,38,51),(0x485e90288cf969e,40,51),(0x26b75e6735af16e2,41,50),(0x1bbd7e61147338f9,41,51),(0xcbef3ece2d719a4,42,51),(0xe9b303e0dbc7e4,43,43),(0xf82037d56242878,43,44),(0x2552856107a36ffa,43,47),(0xa0b138beebef11b,43,48),(0x4466c1577b363f7c,43,50),(0x5a4712fc92e55536,43,51),(0xe53c37d46eb20047,44,44),(0xdfef5dbaf1ffa69d,44,50),(0x2a73b5e2ef537bdd,44,52),(0xb5694a8e55f06fe8,45,45),(0x131db7db19a6ce044,45,48),(0x56b38de6191358cb4,45,53),(0x51008237646aba782,46,48),(0xaec77bb062203a6f4,46,53),(0x4b17529a434cce34,48,49),(0x8743fbc0214c2a626,48,53),(0x40ab279b782c9d4ce,49,54),(0x191e6ce863444fb8,50,50),(0x7bf72b7143cab61fc,50,54),(0xc37ff7ca64098328e,52,54),(0xfd6d155af3377b6,53,53),(0xd269e7b20d3f4c54,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3290

namespace W113Vega13.C08.N3291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2a4bfcd,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x6370db4,0x121011000011,[.raw 2 0x3775ff5 34 0x12f02018c3637346e3301c332018c317d2d092b01fa240c203e1438110c10029819]⟩,⟨2,0x788d4c,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040134020304]⟩,⟨2,0x6b29570,0x110101001201,[.raw 2 0x35ddf7d 6 0x13502013402]⟩,⟨2,0xc7738c,0x110121001001,[.raw 2 0x35ddf7d 10 0x1300224020306013402]⟩,⟨2,0xeb12b2,0x1020100111100,[.raw 2 0x1fdf55f 34 0x18c3637346e3301c332018c317d2d092b01fa240c203e1438110c10029819012f02]⟩,⟨2,0xf40d6bf,0x110101020001,[.raw 2 0x35ddffd 13 0x1932012b012a19070134020304]⟩,⟨2,0x27f0e,0x110101021001,[.raw 2 0x35ddf7d 27 0x3235019632322e062b01280a21141f141c14121410029315013402]⟩,⟨2,0x6724593,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x1360214341933192f142c012b1427081f041e021d021a021814104b19]⟩,⟨2,0x1021d4,0x1001001210011,[.raw 2 0x1f7ddf5 33 0x13602010403a933039030102b012801aa1e0a1b0a1a01a01801a0100a0f06d215]⟩,⟨2,0x12ef7df,0x1101001210001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,0x65643b7,0x110110201110,[.raw 2 0x35d7f57 29 0x14341933192f142c012b1427081f041e021d021a021814104b19013602]⟩,⟨2,0x173be17,0x120100111100,[.raw 2 0x37df55f 22 0x193469331932012b1620161d161a160f01a011012e02]⟩,⟨2,0x365d5cf,0x110110201100,[.raw 2 0x35d7f5f 33 0x3a933039030102b012801aa1e0a1b0a1a01a01801a0100a0f06d2150136020104]⟩,⟨2,0x358950f,0x1001010121110,[.raw 2 0x1f77757 13 0x1340203041932012b012a1907]⟩,⟨2,0x19591c6,0x1021011000011,[.raw 2 0x1f75ff5 22 0x12e02193469331932012b1620161d161a160f01a011]⟩,⟨2,0x2cea001,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3291.length) := [(6203,0,0),(14404,0,1),(15035,0,2),(14191,0,3),(13126,0,4),(14214,0,5),(15133,0,6),(15278,0,7),(15105,0,8),(15089,0,9),(14894,0,10),(14000,0,11),(14441,0,12),(0x85fe2069,0,50),(6815,1,1),(14787,1,2),(12773,1,3),(14156,1,4),(14340,1,5),(15133,1,6),(13874,1,7),(15253,1,8),(14935,1,9),(14304,1,10),(13618,1,11),(13657,1,12),(0x6034f034,1,14),(0x1346d2046,1,36),(0x390c3eeb,1,48),(0x8d680bc,1,52),(7009,2,2),(13878,2,3),(14599,2,4),(14313,2,5),(13954,2,6),(13747,2,7),(14171,2,8),(14067,2,9),(14605,2,10),(14513,2,11),(14146,2,12),(6215,3,3),(13582,3,4),(14804,3,5),(15432,3,6),(14111,3,7),(15294,3,8),(14965,3,9),(14799,3,10),(11817,3,11),(0x1524c875,3,12),(0x25ce209e,3,14),(6430,4,4),(14580,4,5),(15243,4,6),(14654,4,7),(15110,4,8),(15022,4,9),(15006,4,10),(13716,4,11),(13906,4,12),(7097,5,5),(14167,5,6),(14858,5,7),(14093,5,8),(14203,5,9),(14258,5,10),(14256,5,11),(14356,5,12),(6675,6,6),(14215,6,7),(13459,6,8),(13623,6,9),(14175,6,10),(15365,6,11),(14868,6,12),(6570,7,7),(14319,7,8),(14305,7,9),(14132,7,10),(14072,7,11),(14793,7,12),(6760,8,8),(13643,8,9),(14125,8,10),(15618,8,11),(14696,8,12),(6902,9,9),(14189,9,10),(15074,9,11),(14523,9,12),(6855,10,10),(14992,10,11),(14827,10,12),(6320,11,11),(12851,11,12),(0xfdab40,11,43),(0x150888df,11,50),(6322,12,12),(0x30114aa,12,17),(0x352d3f4,12,24),(0x4385229,12,43),(0x504bc72,14,29),(0x43b5add,14,31),(0x1f8c4f5f,14,36),(0x14a69f,14,43),(0x1d5ba853,14,49),(0x18567c35,14,51),(0x1480414c,14,53),(0x3a845af2,16,51),(0x12f90195,17,36),(0x20c3862,18,50),(0xc67c1c3,19,50),(0x879d4f1,24,45),(0x58b287a,27,50),(0x5abaf8c,27,51),(0x4acf924,28,50),(0x11dd4194,29,50),(0xcbdd2,29,52),(0xa1b2f09,31,50),(0x121de987,31,51),(0x567e717,35,36),(0x19f4567,35,43),(0x5a9b6e61,35,49),(0x1314253,36,43),(0x89a05351,36,45),(0x124d04566,36,49),(0x172c22781,36,50),(0x4f7eff4c,36,51),(0x260cda40,36,52),(0xbeb81859,36,54),(0x1614d073,39,51),(0xe5f25,43,43),(0x3adbdee,43,45),(0x1343389,43,47),(0xf7e091,43,48),(0x2e5b64,43,50),(0x1fe7207,43,51),(0x151f1ed,43,53),(0x1760bff2,45,48),(0xc60cbf2,45,49),(0x1e791fab,45,53),(0x3da6941d,46,48),(0x27925d2f,47,51),(0x50afa100,48,49),(0x54b88dfd,48,50),(0x15718ae3,48,51),(0x26bdbf2b,48,53),(0x444e43a2,48,54),(0xa23340d,49,51),(0x7272a41,49,52),(0x72cc0276,50,51),(0x3c60611d,50,53),(0x1329b1,51,51),(0x1820b06b,52,53),(0x61f65397,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x109e9d1,![4,0,2,-3,0,1,3,-4,2,1,-4,4,-1]),(0x3b27d9a,![0,1,1,4,2,-1,-2,2,-2,-1,-1,3,1]),(0x68ff6,![1,14,9,40,15,-9,-15,24,-21,-13,-13,30,10]),(0x68a275f,![1,-2,0,0,0,1,1,-2,-1,0,-1,1,4]),(0x47c48,![8,40,14,-30,2,-15,-7,-23,10,1,11,38,-2]),(84693,![24,27,-12,26,17,3,-26,-27,-19,-15,-5,40,33]),(0x19649,![19,22,-21,-14,-6,-1,-16,7,-17,-18,26,-4,-40]),(0x22d5cf,![40,-31,-4,-8,1,17,13,-23,-2,-1,-20,0,-14])]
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
theorem conclusion : AffineWireTree.Solves t3291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3291

namespace W113Vega13.C08.N3292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x29725,0x110121001101,[.raw 2 0x35ddf5d 34 0x1af3301fa307d2e7d2d0c2b022601fa2401be1f321814176411140e03db19013502]⟩,⟨2,0x2cd8c,0x110101021101,[.raw 2 0x35ddf5d 26 0x55330531502e072b04262821241f02150412201101b915013502]⟩,⟨2,35958,0x110121001001,[.raw 2 0x35ddf7d 10 0x1300224020306013402]⟩,⟨2,0x1c772,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,96533,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,34697,0x110101021001,[.raw 2 0x35ddf7d 25 0x1963302ac3201962e0c2b072846213c1f3c1204f111013402]⟩,⟨2,0x21456,0x120100111100,[.raw 2 0x37df55f 23 0x19354b33012b01260a210a200a1d0a1a0a0f6413012e02]⟩,⟨2,15729,0x1001010120010,[.raw 2 0x1f777f7 26 0x1350255330531502e072b04262821241f02150412201101b915]⟩,⟨2,0x189ed,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x1ad54,0x1001010121110,[.raw 2 0x1f77757 13 0x1340203041932012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3292.length) := [(487,0,0),(2814,0,1),(2270,0,2),(2135,0,3),(1121,0,4),(2641,0,5),(2480,0,6),(2583,0,7),(2461,0,8),(2607,0,9),(2642,0,10),(1985,0,11),(1882,0,12),(948,1,1),(2552,1,2),(2591,1,3),(2645,1,4),(1757,1,5),(2108,1,6),(2295,1,7),(2141,1,8),(2129,1,9),(1762,1,10),(2511,1,11),(2578,1,12),(976,2,2),(1509,2,3),(2471,2,4),(2383,2,5),(2132,2,6),(1795,2,7),(2105,2,8),(2045,2,9),(2294,2,10),(2109,2,11),(1682,2,12),(1075,3,3),(2314,3,4),(2712,3,5),(2043,3,6),(2236,3,7),(2082,3,8),(2080,3,9),(2361,3,10),(952,3,11),(1084,3,12),(0xf054b,3,14),(0xfc8e2,3,36),(62679,3,43),(0x333b8,3,50),(0x1ac179,3,51),(0x839841,3,53),(495,4,4),(2544,4,5),(2595,4,6),(2430,4,7),(2426,4,8),(2536,4,9),(2581,4,10),(2556,4,11),(2532,4,12),(906,5,5),(2091,5,6),(2442,5,7),(2164,5,8),(2146,5,9),(1903,5,10),(2318,5,11),(2478,5,12),(1010,6,6),(2177,6,7),(2086,6,8),(2082,6,9),(2122,6,10),(2131,6,11),(2042,6,12),(0x4ec597,6,36),(0x38ccc0,6,48),(0x2b3673,6,49),(0xb825e,6,53),(966,7,7),(2101,7,8),(2031,7,9),(2137,7,10),(1682,7,11),(1875,7,12),(998,8,8),(2019,8,9),(2175,8,10),(2375,8,11),(2345,8,12),(977,9,9),(2117,9,10),(2401,9,11),(2298,9,12),(1018,10,10),(2395,10,11),(2500,10,12),(790,11,11),(1227,11,12),(462,12,12),(0x4f15e,12,31),(0x1bb7e,12,43),(44840,14,24),(28610,14,29),(0x2ca67,14,31),(0x6b78e,14,49),(0x95504,17,36),(0x23db7,17,49),(0x6f041,17,50),(58084,17,53),(0xb5520,18,36),(0x4e1a5,18,48),(0xa7726,18,50),(0x18dcb,19,48),(37482,20,50),(0xae85b,21,36),(0x7455e,22,51),(92496,23,50),(0x2278e,23,51),(25008,24,31),(27994,24,45),(0x52eda,24,50),(0x5e221,24,51),(0xa36d4,24,53),(0x9852a,26,51),(39024,28,51),(36721,29,45),(42685,29,48),(0x2126a,29,50),(0x10ef74,31,36),(56805,31,48),(0xbfa53,31,49),(0x15bd6b,31,50),(0xb48ff,31,51),(0xbb59e,31,53),(0x67a3b,32,51),(0x409bf,33,36),(99927,33,48),(0x641ee,33,50),(0x639ae,33,51),(0x145852,35,36),(41700,35,43),(0x21b73,35,49),(26508,36,43),(0x178eac,36,45),(0x19aac,36,46),(46777,38,51),(3825,43,43),(22977,43,45),(83863,43,46),(38874,43,47),(47485,43,48),(25400,43,50),(86103,43,51),(0x19330,43,53),(58983,44,48),(0x1b94fe,45,49),(0x1a13ee,46,48),(0x58bbb,46,50),(0x86d87,46,53),(0x1b922b,48,51),(48802,49,50),(0x184066,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29106,![3,-1,-4,2,-2,3,2,1,-1,-1,-2,2,0]),(406,![19,-22,40,25,6,-28,6,0,8,8,-21,33,40]),(81,![14,-7,-1,40,0,-5,-9,27,-16,-16,-9,22,22]),(39090,![2,1,1,-2,-1,0,2,-4,0,0,0,4,4]),(115,![17,7,8,-19,-6,5,17,-40,-4,-5,-2,39,36]),(34122,![0,1,4,3,2,-2,-1,4,-1,-1,-3,3,-1]),(3,![8,4,31,-34,3,-12,14,-36,8,8,-7,40,24]),(1934,![13,5,13,40,1,-4,-5,21,-8,-8,-17,7,4])]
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
theorem conclusion : AffineWireTree.Solves t3292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3292

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3292 : AffineWireTree.Solves t3292 goal := N3292.conclusion
theorem solve3291 : AffineWireTree.Solves t3291 goal := N3291.conclusion
theorem solve3290 : AffineWireTree.Solves t3290 goal := N3290.conclusion
theorem solve3289 : AffineWireTree.Solves t3289 goal := AffineWireTree.combine t3289 l3289 goal solve3290 solve3291
theorem solve3288 : AffineWireTree.Solves t3288 goal := AffineWireTree.combine t3288 l3288 goal solve3289 solve3292
theorem solve3287 : AffineWireTree.Solves t3287 goal := N3287.conclusion
theorem solve3286 : AffineWireTree.Solves t3286 goal := N3286.conclusion
theorem solve3285 : AffineWireTree.Solves t3285 goal := AffineWireTree.combine t3285 l3285 goal solve3286 solve3287
theorem solve3284 : AffineWireTree.Solves t3284 goal := N3284.conclusion
theorem solve3283 : AffineWireTree.Solves t3283 goal := N3283.conclusion
theorem solve3282 : AffineWireTree.Solves t3282 goal := AffineWireTree.combine t3282 l3282 goal solve3283 solve3284
theorem solve3281 : AffineWireTree.Solves t3281 goal := N3281.conclusion
theorem solve3280 : AffineWireTree.Solves t3280 goal := N3280.conclusion
theorem solve3279 : AffineWireTree.Solves t3279 goal := AffineWireTree.combine t3279 l3279 goal solve3280 solve3281
theorem solve3278 : AffineWireTree.Solves t3278 goal := N3278.conclusion
theorem solve3277 : AffineWireTree.Solves t3277 goal := AffineWireTree.combine t3277 l3277 goal solve3278 solve3279
theorem solve3276 : AffineWireTree.Solves t3276 goal := AffineWireTree.combine t3276 l3276 goal solve3277 solve3282
theorem solve3275 : AffineWireTree.Solves t3275 goal := N3275.conclusion
theorem solve3274 : AffineWireTree.Solves t3274 goal := AffineWireTree.combine t3274 l3274 goal solve3275 solve3276
theorem solve3273 : AffineWireTree.Solves t3273 goal := AffineWireTree.combine t3273 l3273 goal solve3274 solve3285
theorem solve3272 : AffineWireTree.Solves t3272 goal := AffineWireTree.combine t3272 l3272 goal solve3273 solve3288
theorem solve3271 : AffineWireTree.Solves t3271 goal := N3271.conclusion
theorem solve3270 : AffineWireTree.Solves t3270 goal := N3270.conclusion
theorem solve3269 : AffineWireTree.Solves t3269 goal := N3269.conclusion
theorem solve3268 : AffineWireTree.Solves t3268 goal := AffineWireTree.combine t3268 l3268 goal solve3269 solve3270
theorem solve3267 : AffineWireTree.Solves t3267 goal := AffineWireTree.combine t3267 l3267 goal solve3268 solve3271
theorem solve3266 : AffineWireTree.Solves t3266 goal := N3266.conclusion
theorem solve3265 : AffineWireTree.Solves t3265 goal := AffineWireTree.combine t3265 l3265 goal solve3266 solve3267
theorem solve3264 : AffineWireTree.Solves t3264 goal := N3264.conclusion
theorem solve3263 : AffineWireTree.Solves t3263 goal := N3263.conclusion
theorem solve3262 : AffineWireTree.Solves t3262 goal := N3262.conclusion
theorem solve3261 : AffineWireTree.Solves t3261 goal := AffineWireTree.combine t3261 l3261 goal solve3262 solve3263
theorem solve3260 : AffineWireTree.Solves t3260 goal := N3260.conclusion
theorem solve3259 : AffineWireTree.Solves t3259 goal := AffineWireTree.combine t3259 l3259 goal solve3260 solve3261
theorem solve3258 : AffineWireTree.Solves t3258 goal := AffineWireTree.combine t3258 l3258 goal solve3259 solve3264
theorem solve3257 : AffineWireTree.Solves t3257 goal := N3257.conclusion
theorem solve3256 : AffineWireTree.Solves t3256 goal := AffineWireTree.combine t3256 l3256 goal solve3257 solve3258
theorem solve3255 : AffineWireTree.Solves t3255 goal := AffineWireTree.combine t3255 l3255 goal solve3256 solve3265
theorem solve3254 : AffineWireTree.Solves t3254 goal := N3254.conclusion
theorem solve3253 : AffineWireTree.Solves t3253 goal := N3253.conclusion
theorem solve3252 : AffineWireTree.Solves t3252 goal := N3252.conclusion
theorem solve3251 : AffineWireTree.Solves t3251 goal := AffineWireTree.combine t3251 l3251 goal solve3252 solve3253
theorem solve3250 : AffineWireTree.Solves t3250 goal := N3250.conclusion
theorem solve3249 : AffineWireTree.Solves t3249 goal := N3249.conclusion
theorem solve3248 : AffineWireTree.Solves t3248 goal := AffineWireTree.combine t3248 l3248 goal solve3249 solve3250
theorem solve3247 : AffineWireTree.Solves t3247 goal := AffineWireTree.combine t3247 l3247 goal solve3248 solve3251
theorem solve3246 : AffineWireTree.Solves t3246 goal := N3246.conclusion
theorem solve3245 : AffineWireTree.Solves t3245 goal := N3245.conclusion
theorem solve3244 : AffineWireTree.Solves t3244 goal := AffineWireTree.combine t3244 l3244 goal solve3245 solve3246
theorem solve3243 : AffineWireTree.Solves t3243 goal := N3243.conclusion
theorem solve3242 : AffineWireTree.Solves t3242 goal := N3242.conclusion
theorem solve3241 : AffineWireTree.Solves t3241 goal := AffineWireTree.combine t3241 l3241 goal solve3242 solve3243
theorem solve3240 : AffineWireTree.Solves t3240 goal := AffineWireTree.combine t3240 l3240 goal solve3241 solve3244
theorem solve3239 : AffineWireTree.Solves t3239 goal := AffineWireTree.combine t3239 l3239 goal solve3240 solve3247
theorem solve3238 : AffineWireTree.Solves t3238 goal := N3238.conclusion
theorem solve3237 : AffineWireTree.Solves t3237 goal := N3237.conclusion
theorem solve3236 : AffineWireTree.Solves t3236 goal := AffineWireTree.combine t3236 l3236 goal solve3237 solve3238
theorem solve3235 : AffineWireTree.Solves t3235 goal := N3235.conclusion
theorem solve3234 : AffineWireTree.Solves t3234 goal := AffineWireTree.combine t3234 l3234 goal solve3235 solve3236
theorem solve3233 : AffineWireTree.Solves t3233 goal := N3233.conclusion
theorem solve3232 : AffineWireTree.Solves t3232 goal := N3232.conclusion
theorem solve3231 : AffineWireTree.Solves t3231 goal := AffineWireTree.combine t3231 l3231 goal solve3232 solve3233
theorem solve3230 : AffineWireTree.Solves t3230 goal := AffineWireTree.combine t3230 l3230 goal solve3231 solve3234
theorem solve3229 : AffineWireTree.Solves t3229 goal := AffineWireTree.combine t3229 l3229 goal solve3230 solve3239
theorem solve3228 : AffineWireTree.Solves t3228 goal := AffineWireTree.combine t3228 l3228 goal solve3229 solve3254
theorem solve3227 : AffineWireTree.Solves t3227 goal := AffineWireTree.combine t3227 l3227 goal solve3228 solve3255
theorem solve3226 : AffineWireTree.Solves t3226 goal := N3226.conclusion
theorem solve3225 : AffineWireTree.Solves t3225 goal := N3225.conclusion
theorem solve3224 : AffineWireTree.Solves t3224 goal := N3224.conclusion
theorem solve3223 : AffineWireTree.Solves t3223 goal := N3223.conclusion
theorem solve3222 : AffineWireTree.Solves t3222 goal := AffineWireTree.combine t3222 l3222 goal solve3223 solve3224
theorem solve3221 : AffineWireTree.Solves t3221 goal := AffineWireTree.combine t3221 l3221 goal solve3222 solve3225
theorem solve3220 : AffineWireTree.Solves t3220 goal := N3220.conclusion
theorem solve3219 : AffineWireTree.Solves t3219 goal := AffineWireTree.combine t3219 l3219 goal solve3220 solve3221
theorem solve3218 : AffineWireTree.Solves t3218 goal := AffineWireTree.combine t3218 l3218 goal solve3219 solve3226
theorem solve3217 : AffineWireTree.Solves t3217 goal := N3217.conclusion
theorem solve3216 : AffineWireTree.Solves t3216 goal := N3216.conclusion
theorem solve3215 : AffineWireTree.Solves t3215 goal := AffineWireTree.combine t3215 l3215 goal solve3216 solve3217
theorem solve3214 : AffineWireTree.Solves t3214 goal := AffineWireTree.combine t3214 l3214 goal solve3215 solve3218
theorem solve3213 : AffineWireTree.Solves t3213 goal := AffineWireTree.combine t3213 l3213 goal solve3214 solve3227
theorem solve3212 : AffineWireTree.Solves t3212 goal := N3212.conclusion
theorem solve3211 : AffineWireTree.Solves t3211 goal := N3211.conclusion
theorem solve3210 : AffineWireTree.Solves t3210 goal := AffineWireTree.combine t3210 l3210 goal solve3211 solve3212
theorem solve3209 : AffineWireTree.Solves t3209 goal := AffineWireTree.combine t3209 l3209 goal solve3210 solve3213
theorem solve3208 : AffineWireTree.Solves t3208 goal := AffineWireTree.combine t3208 l3208 goal solve3209 solve3272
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
    have v2787 : Valid t2787 x := by
      refine push_valid 38 t2383 ⟨negLinear l2383, true⟩ x v2383 ?_
      change 0 < evalLinear (negLinear l2383) x
      rw [evalLinear_neg, e2383]
      exact neg_pos.mpr (hneg 4414 (by decide))
    have e2787 : evalLinear l2787 x = signedMass w 5767 := eval_mask w 5767 l2787 (by decide +kernel)
    have v2788 : Valid t2788 x := by
      refine push_valid 38 t2787 ⟨l2787, false⟩ x v2787 ?_
      change 0 ≤ evalLinear l2787 x
      rw [e2787]
      exact hpos 5767 (by decide)
    have e2788 : evalLinear l2788 x = signedMass w 4775 := eval_mask w 4775 l2788 (by decide +kernel)
    have v3208 : Valid t3208 x := by
      refine push_valid 38 t2788 ⟨negLinear l2788, true⟩ x v2788 ?_
      change 0 < evalLinear (negLinear l2788) x
      rw [evalLinear_neg, e2788]
      exact neg_pos.mpr (hneg 4775 (by decide))
    exact solve3208 x (fun j => hw.nonneg _) (weights_mass w hw) v3208
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
