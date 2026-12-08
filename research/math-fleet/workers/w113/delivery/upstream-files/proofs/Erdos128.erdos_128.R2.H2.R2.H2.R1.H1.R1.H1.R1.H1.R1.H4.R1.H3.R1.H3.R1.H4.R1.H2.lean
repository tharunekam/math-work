import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
def t11198 := AffineClosure.negative t11068 l11068
def l11198 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t11298 := AffineClosure.negative t11198 l11198
def l11298 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11299 := AffineClosure.positive t11298 l11298
def l11299 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11300 := AffineClosure.positive t11299 l11299
def l11300 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t11301 := AffineClosure.positive t11300 l11300
def t11302 := AffineClosure.negative t11300 l11300
def t11303 := AffineClosure.negative t11299 l11299
def l11303 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t11304 := AffineClosure.positive t11303 l11303
def l11304 : Linear 13 := ![-1,1,1,1,1,-1,-1,1,1,-1,-1,1,-1]
def t11305 := AffineClosure.positive t11304 l11304
def l11305 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11306 := AffineClosure.positive t11305 l11305
def l11306 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,-1]
def t11307 := AffineClosure.positive t11306 l11306
def t11308 := AffineClosure.negative t11306 l11306
def t11309 := AffineClosure.negative t11305 l11305
def l11309 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11310 := AffineClosure.positive t11309 l11309
def t11311 := AffineClosure.negative t11309 l11309
def l11311 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11312 := AffineClosure.positive t11311 l11311
def t11313 := AffineClosure.negative t11311 l11311
def l11313 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t11314 := AffineClosure.positive t11313 l11313
def t11315 := AffineClosure.negative t11313 l11313
def l11315 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11316 := AffineClosure.positive t11315 l11315
def t11317 := AffineClosure.negative t11315 l11315
def t11318 := AffineClosure.negative t11304 l11304
def l11318 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t11319 := AffineClosure.positive t11318 l11318
def l11319 : Linear 13 := ![-1,-1,1,1,-1,1,1,-1,1,-1,-1,1,1]
def t11320 := AffineClosure.positive t11319 l11319
def t11321 := AffineClosure.negative t11319 l11319
def l11321 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t11322 := AffineClosure.positive t11321 l11321
def t11323 := AffineClosure.negative t11321 l11321
def l11323 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11324 := AffineClosure.positive t11323 l11323
def t11325 := AffineClosure.negative t11323 l11323
def l11325 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t11326 := AffineClosure.positive t11325 l11325
def l11326 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t11327 := AffineClosure.positive t11326 l11326
def t11328 := AffineClosure.negative t11326 l11326
def t11329 := AffineClosure.negative t11325 l11325
def t11330 := AffineClosure.negative t11318 l11318
def t11331 := AffineClosure.negative t11303 l11303
def l11331 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11332 := AffineClosure.positive t11331 l11331
def t11333 := AffineClosure.negative t11331 l11331
def l11333 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11334 := AffineClosure.positive t11333 l11333
def l11334 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t11335 := AffineClosure.positive t11334 l11334
def l11335 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t11336 := AffineClosure.positive t11335 l11335
def t11337 := AffineClosure.negative t11335 l11335
def l11337 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t11338 := AffineClosure.positive t11337 l11337
def l11338 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t11339 := AffineClosure.positive t11338 l11338
def t11340 := AffineClosure.negative t11338 l11338
def t11341 := AffineClosure.negative t11337 l11337
def t11342 := AffineClosure.negative t11334 l11334
def t11343 := AffineClosure.negative t11333 l11333
def t11344 := AffineClosure.negative t11298 l11298
def l11344 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11345 := AffineClosure.positive t11344 l11344
def l11345 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11346 := AffineClosure.positive t11345 l11345
def l11346 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,1]
def t11347 := AffineClosure.positive t11346 l11346
def l11347 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t11348 := AffineClosure.positive t11347 l11347
def l11348 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11349 := AffineClosure.positive t11348 l11348
def t11350 := AffineClosure.negative t11348 l11348
def t11351 := AffineClosure.negative t11347 l11347
def l11351 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t11352 := AffineClosure.positive t11351 l11351
def l11352 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11353 := AffineClosure.positive t11352 l11352
def t11354 := AffineClosure.negative t11352 l11352
def l11354 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11355 := AffineClosure.positive t11354 l11354
def t11356 := AffineClosure.negative t11354 l11354
def t11357 := AffineClosure.negative t11351 l11351
def l11357 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11358 := AffineClosure.positive t11357 l11357
def t11359 := AffineClosure.negative t11357 l11357
def t11360 := AffineClosure.negative t11346 l11346
def l11360 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11361 := AffineClosure.positive t11360 l11360
def t11362 := AffineClosure.negative t11360 l11360
def l11362 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t11363 := AffineClosure.positive t11362 l11362
def t11364 := AffineClosure.negative t11362 l11362
def t11365 := AffineClosure.negative t11345 l11345
def l11365 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11366 := AffineClosure.positive t11365 l11365
def t11367 := AffineClosure.negative t11365 l11365
def l11367 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11368 := AffineClosure.positive t11367 l11367
def t11369 := AffineClosure.negative t11367 l11367
def l11369 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,-1]
def t11370 := AffineClosure.positive t11369 l11369
def t11371 := AffineClosure.negative t11369 l11369
def t11372 := AffineClosure.negative t11344 l11344
def l11372 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t11373 := AffineClosure.positive t11372 l11372
def l11373 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11374 := AffineClosure.positive t11373 l11373
def t11375 := AffineClosure.negative t11373 l11373
def l11375 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11376 := AffineClosure.positive t11375 l11375
def l11376 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t11377 := AffineClosure.positive t11376 l11376
def l11377 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,1,1]
def t11378 := AffineClosure.positive t11377 l11377
def l11378 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11379 := AffineClosure.positive t11378 l11378
def l11379 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t11380 := AffineClosure.positive t11379 l11379
def t11381 := AffineClosure.negative t11379 l11379
def t11382 := AffineClosure.negative t11378 l11378
def t11383 := AffineClosure.negative t11377 l11377
def t11384 := AffineClosure.negative t11376 l11376
def l11384 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t11385 := AffineClosure.positive t11384 l11384
def t11386 := AffineClosure.negative t11384 l11384
def t11387 := AffineClosure.negative t11375 l11375
def l11387 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t11388 := AffineClosure.positive t11387 l11387
def t11389 := AffineClosure.negative t11387 l11387
def l11389 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t11390 := AffineClosure.positive t11389 l11389
def t11391 := AffineClosure.negative t11389 l11389
def t11392 := AffineClosure.negative t11372 l11372
def l11392 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t11393 := AffineClosure.positive t11392 l11392
def l11393 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11394 := AffineClosure.positive t11393 l11393
def t11395 := AffineClosure.negative t11393 l11393
def t11396 := AffineClosure.negative t11392 l11392
def l11396 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,1,-1]
def t11397 := AffineClosure.positive t11396 l11396
def l11397 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11398 := AffineClosure.positive t11397 l11397
def t11399 := AffineClosure.negative t11397 l11397
def l11399 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,1,1,-1,-1]
def t11400 := AffineClosure.positive t11399 l11399
def t11401 := AffineClosure.negative t11399 l11399
def l11401 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11402 := AffineClosure.positive t11401 l11401
def l11402 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t11403 := AffineClosure.positive t11402 l11402
def t11404 := AffineClosure.negative t11402 l11402
def t11405 := AffineClosure.negative t11401 l11401
def t11406 := AffineClosure.negative t11396 l11396
def l11406 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,1,-1]
def t11407 := AffineClosure.positive t11406 l11406
def t11408 := AffineClosure.negative t11406 l11406
end W113Vega13.C00

namespace W113Vega13.C00.N11301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x56f88,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x31ba5,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,80145,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x3d132,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x1accf,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11301.length) := [(4778,0,0),(7704,0,1),(8231,0,2),(8436,0,3),(11046,0,4),(8752,0,5),(8971,0,6),(10553,0,7),(8362,0,8),(7346,0,9),(10699,0,10),(9485,0,11),(9557,0,12),(0x2bba05,0,44),(5475,1,1),(9379,1,2),(9438,1,3),(7500,1,4),(8914,1,5),(9143,1,6),(7183,1,7),(8942,1,8),(10136,1,9),(7409,1,10),(8683,1,11),(8439,1,12),(4474,2,2),(9199,2,3),(9439,2,4),(8777,2,5),(8678,2,6),(8896,2,7),(8634,2,8),(9096,2,9),(8997,2,10),(9569,2,11),(8938,2,12),(0x36734d,2,34),(5223,3,3),(9192,3,4),(8607,3,5),(8330,3,6),(8801,3,7),(8355,3,8),(9353,3,9),(8450,3,10),(10892,3,11),(8539,3,12),(4973,4,4),(8125,4,5),(8265,4,6),(10668,4,7),(9121,4,8),(8674,4,9),(8558,4,10),(0xc72b4,4,11),(9020,4,12),(12503,4,40),(0x765d5,4,44),(0x3aacc4,4,45),(4708,5,5),(9369,5,6),(8340,5,7),(9174,5,8),(8937,5,9),(9102,5,10),(7806,5,11),(8880,5,12),(4902,6,6),(8373,6,7),(8971,6,8),(8559,6,9),(8901,6,10),(7303,6,11),(9141,6,12),(5463,7,7),(8980,7,8),(8246,7,9),(9522,7,10),(10382,7,11),(9308,7,12),(0x10a92e,7,50),(4450,8,8),(8714,8,9),(9655,8,10),(8121,8,11),(9148,8,12),(4705,9,9),(8877,9,10),(9153,9,11),(8690,9,12),(4504,10,10),(8540,10,11),(8918,10,12),(0x2371f3,10,44),(0xee124,10,46),(6519,11,11),(8646,11,12),(4562,12,12),(4683,13,26),(0x4cc84,13,35),(0x44307,13,44),(0x5ce70,13,46),(0x35ee7,13,49),(0x76bb0,14,34),(0x238df,14,49),(0x2759a,20,46),(37416,24,25),(0x1238ae,24,34),(0x9198e,24,35),(0x26816,24,44),(76335,24,46),(0x39955,24,47),(0x2f81f,24,48),(0x4d1a3,25,29),(0x5172f,25,32),(0x16d56b,25,35),(0xfe02e,25,44),(55815,25,52),(2463,26,40),(0x1d5d4,26,44),(0x1fce7,27,46),(30419,29,32),(0x40a5c,29,35),(0x449cf,29,36),(15778,29,38),(2355,29,40),(0x1eb33,29,46),(0x4bd0e,29,48),(0x26851,29,50),(52928,29,51),(0x13c74c,32,34),(0x61de2,32,36),(0x152263,32,44),(0x6f780,32,48),(0x3d656,32,49),(86628,33,34),(0x10720d,33,45),(0x190d5,33,47),(0x58b54,34,45),(0x1b0da1,34,46),(0x4a64c,34,50),(0xc93ee,34,51),(0x2e1f1a,35,36),(0xc8664,35,43),(0x9070b,35,44),(0x397155,35,45),(0x33cb97,35,46),(0x195682,35,49),(77211,36,45),(0xc5ab5,36,52),(2177,38,46),(41100,40,49),(1680,40,50),(0x158758,43,44),(0x45170,43,46),(0x9f084,43,49),(21543,44,44),(0xf3552,44,46),(0x3a9be,44,49),(0x63de5,45,45),(0x75995,45,46),(0x122906,45,49),(0x1c0dd,46,52),(0x170b8c,47,50),(0x4caae,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(416,![19,-37,-13,-34,1,15,8,13,15,-18,37,-40,8]),(1377,![25,-18,-17,-22,1,2,31,8,5,-21,-5,-40,14]),(63,![40,-16,19,2,-28,-10,-9,4,27,26,-40,7,-10]),(13255,![3,-3,0,0,4,-1,-1,4,-1,-2,1,4,1]),(598,![32,-26,1,5,40,-14,-9,38,-10,-19,10,39,8]),(83018,![1,-4,0,0,1,1,2,3,1,0,2,-4,-3]),(1096,![21,-29,9,12,7,-16,-31,27,20,19,-10,40,-9]),(32966,![0,1,2,-4,0,-1,-1,1,2,2,-3,-3,1]),(634,![4,14,20,-40,0,-15,-6,13,20,18,-27,-27,11]),(1364,![28,-15,-40,-7,34,17,20,-14,-24,35,-33,2,16])]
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
theorem conclusion : AffineWireTree.Solves t11301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11301

namespace W113Vega13.C00.N11302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x156d75cd38970d6160,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0xac0582f2a5a0e72bc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x9aa22ca35e8104258,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x1691a2f067ba3650e4,0x110101000120,[.raw 2 0x35ddfdf 19 0x12d020534052f052c021d041a021902100f0f]⟩,⟨2,0x14bfcaaa7e4e837320,0x1001010111021,[.raw 2 0x1f7757d 19 0x534052f052c021d041a021902100f0f012d02]⟩,⟨2,0x4c9ec624cd251cd54,0x1011010002111,[.raw 2 0x1d77fd5 12 0x12c0202040134012f012d06]⟩,⟨2,0x2ee7532bdd343a362,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012e06]⟩,⟨2,0x8bc0ad4a03979aef0,0x1111012000011,[.raw 2 0x1577ff5 12 0x12f012d012b060134020204]⟩,⟨2,0x51c0da9bb6338a7f6,0x11011002011,[.raw 2 0x3d75ff5 10 0x131012e012c06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11302.length) := [(0xcc7b80143dd92e9c,4,32),(0x99db7ca71e84f300c,4,33),(0x68d7da56d33ff4a37e,11,51),(0x5164360530febfda4,13,17),(0x110591f68c212f05c0,13,32),(0x4575e1d4484274c60,13,33),(0x85f4f49c40d98318c,13,44),(0x1e8e423322b3f0f2a6,13,47),(0x5b49b92360472e9d6,13,49),(0x4fa49870d6410d204,13,50),(0x1f4bcdc778a4dbe6c,13,52),(0x6a7ba1530b61bfaa8,14,29),(0x3042c3036c37d2898,14,46),(0x1e9f935ab3d79f9d4,15,24),(0xb5d8e002d105ce5d4,15,29),(0x241dcff82b3900f2f8,15,34),(0x32f5abb096138d77ea,15,44),(0x5910235bcda9e6c486,15,46),(0x6341a544a12742e94,15,50),(0x128396bcf7314d8e26,16,44),(0x1814fdb442e5d7620,17,29),(0x81a503423b8902fb8,17,45),(0x9892172d379f43e40,17,51),(0x5508f78956a931946,18,45),(0x735c395ef63e3b62c,20,52),(0xe7f85b4b3724dff10,21,34),(0x9fcbc0eac33bb7456,22,44),(0x3cccc1a2d83ecc2f16,22,46),(0xfec69e01ad7b6a99e,22,52),(0x349eb3204168be7f44,23,35),(0xa6b405895abec7d0,24,24),(0x17fafee173662cb6f0,24,26),(0x1d549af6dc3b39844,24,28),(0x9477d8049460af04,24,32),(0x24e2f7a138b20cc2c8,24,34),(0xd11321ee217d2f0c,24,41),(0x5170d1e9646827c22,24,42),(0x199d292deff8b6a9fe,24,47),(0x177e8d209b8adac1e,24,48),(0x28d93bcdaa2f476a,24,50),(0x15b78093c85e133cbc,24,51),(0x1fbdc6b9763f54fc50,25,29),(0xf7d44f81e5b2473a34,25,35),(0x6ca5b5b2b193ee1488,25,44),(0x2242fcb06cba718070,25,52),(0x612765af6fe011894,26,29),(0x335c2e8a6452b3dce8,26,35),(0x5ee5aec001256c1540,26,44),(0x6341a544a12742e94,26,47),(0xa71d66218ce3df41e,26,51),(0xbd3c52e4e04ebb5c0,27,29),(0x10e932b0a4061a8952,27,46),(0xb0465cd71c6529b60,28,46),(0x35c041be38d97d674,29,33),(0x6e6aeba8f4046cd2,29,40),(0xfc7175828ee3f324,29,42),(0x512743f082644462c,29,46),(0x16548278de9af06e62,29,48),(0x3afb9c6898e0072ba,29,50),(0x92a41612a9e28ccd0,30,44),(0xaecda79e08dfbcae8,31,35),(0x9e49d0aa561fded568,32,34),(0x5f58135b5de4701d64,32,44),(0x399b9f63044b63d950,32,52),(0xd8dc9342eb97677dc,33,34),(0x148dc62326b546cd70,33,35),(0x13a9083bbd9e94726,33,47),(0x1c1f4adbfe9fc2716c,33,52),(0x800775608d5964b2e,34,38),(0x2145b2afd90643082,35,39),(0xa574ae0f6c184989d,38,52),(0x880e58dbbddb8287,39,45),(0x47c5abccd75863d4d,40,44),(0x9dbaf20b802557de,40,46),(0x2339c23ff5dc5c9a0,40,52),(0x453e33677e1a3b103,41,50),(0x414049b9f81b6309a,42,45),(0x4b2aba07db727fb59,42,46),(0xa9d3a8082a13b7b130,43,43),(0x4c7d6f548acb4c4f99,47,51),(0x36fbda9a2a4ad75ad9,50,52),(0x36b0e086f714a64a5f,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11302

namespace W113Vega13.C00.N11307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xa192f450daf2093cf97a,0x11021000011,[.raw 2 0x3d7dff5 21 0x133020a370535053202190211040f020d0a0c1411]⟩,⟨2,0xc0db7bdaefbfde29876,0x100120111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x75f860882ca0dbef8cb8,0x1100120111100,[.raw 2 0x17df55f 21 0xa370535053202190211040f020d0a0c1411013302]⟩,⟨2,0xb82b920ae71cae0f6ec,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x46ceef8e85ee55fab252,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x250815bebd9889986d9e,0x1110010002111,[.raw 2 0x15f7fd5 8 0x136020c04013102]⟩,⟨2,0xc89fbb2e1871d092444,0x100120101100,[.raw 2 0x37df75f 8 0x13702012b020404]⟩,⟨2,0x5fcd6039629c0b6e0ea0,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x259ff3584e6cb59d94f4,0x110101000120,[.raw 2 0x35ddfdf 31 0x12d02193505320f310a300a2f412c14231e2206200e1a12190813040f641b]⟩,⟨2,0x23eca361176a8c707ce4,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020131020c04]⟩,⟨2,0x17b231486cbe0fe58912,0x1001010111021,[.raw 2 0x1f7757d 31 0x193505320f310a300a2f412c14231e2206200e1a12190813040f641b012d02]⟩,⟨2,0x2c74c10e3064757ee30,0x1001210111001,[.raw 2 0x1f7757d 26 0x4b374b324b2c022903281e1d141a0a191e18141701c815012d02]⟩,⟨2,0x2b5498f1baab4477d74a,0x11021010011,[.raw 2 0x3d7ddf5 10 0x1330204040137020c04]⟩,⟨2,0x5444f9709a8a52aa5c4,0x1100100111102,[.raw 2 0x17df55f 10 0x132012f012d06013302]⟩,⟨2,0x15655031480eb6dd07e8,0x11201010011,[.raw 2 0x3d7ddf5 23 0x5330532052d052c0220041d021902180a110137020c04]⟩,⟨2,0x12c0f0584a8aa612e522,0x1100210101100,[.raw 2 0x17f775f 23 0x137020c0405330532052d052c0220041d021902180a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11307.length) := [(0x78d2733299cd91187650,13,29),(0x445d54e4a8e12dbc2efa,13,45),(0x82ea0f5fef6adfb48f3c,13,50),(0x17ef657ffdbb9df0cfe5c,14,34),(0x115bd5b468dfec08509d6,14,53),(0xe7ea314c9df0b93b964,14,55),(0x43c40abf42d6a2e1f690,15,15),(0x64091374ea57621f7ff4,15,34),(0x932b408c7b7a77d39d0e,15,50),(0xbd6c838c58b3acc56866,15,53),(0x49087612b4f421c9560,16,24),(0xc112d4873e6c195f043a,16,50),(0x4438ca19eac89125ac1a,16,54),(0x4f2f00bb172caa9ff828,17,17),(0xa5f1c25ac45823aa1358,17,29),(0x37982504dbac7c179a1e,17,44),(0x345abece7b0fa9199222,17,47),(0x2b86b861683d26102d54,19,24),(0xb0927d7df2c3a52d2054,21,45),(0x1319f4b0310cd848c8f2,23,45),(0x5209c22af225c41ccb80,24,25),(0x6c3d631a7fd7277ffa08,24,34),(0xef55990786a5600078,24,42),(0x24a75b3e58646a94692a0,24,55),(0x23064b9b88d883520258,25,32),(0x2146cdbd5cd557eca31c4,25,35),(0x21dbdc424ea369bddc37c,25,44),(0x1986ffb383d290e63d31c,25,51),(0x2c91cedcf2a53cbab34c,26,26),(0x207d2f582dcaeecfdd8c,26,35),(0xbcbdbfb8170d3ddb4b84,26,50),(0x740aaa1b59b4323cd424,26,54),(0x6ab51d5775d16465f4b0,27,34),(0x1a16279ee1dddd963909c,27,45),(0xc5d0cb1cf357ce64dd0c,27,50),(0x11d9fda1d0a5ab2a3268,29,32),(0x473682cf32d628f153c8,29,47),(0x14ae463d03ab3f4e12fc0,29,48),(0x4e7c9232005cc6d78ee6,29,50),(0x1a213bbbaaa3a5e84943a,29,53),(0x17949789151aa33f04d60,29,55),(0xb4f887e7f2126a2429f8,30,35),(0x14160f858e9880e8d2844,31,44),(0x699d45387eeb4cd1d9a,31,45),(0x397089415312a038e5f80,32,36),(0x9eca01cf5b61ab39272a,32,44),(0x41f70c3c7e6dfc5ed9bc,32,48),(0xb9e7b02c70fcaf86aeac,32,49),(0xc06d0fd6f84778b6df6a,32,51),(0x3da5f7556e4b9f53a64,32,53),(0x399fa5760474be78bc42c,33,35),(0x104bfda6e9b4c6603ea92,33,44),(0x111b4a4942e2555f0156,33,54),(0xe5509e349be8a7765d38,34,53),(0x29059eecaf21202ca6ba,35,38),(0x2a0accb70fff1e8873f6,35,39),(0x36f22b3181c9baceb37c,35,41),(0x2002327a33d52de3a72a,38,44),(0x79eb07b4619f14ff4fb,39,44),(0xa3244d9adfc15a630e7,40,45),(0x1b2c456fd35993238bf6,40,50),(0x2b1d351f41e98e055623,40,51),(0x295d736436a5212e967,41,45),(0x2f280238932b531cf7a9,41,50),(0x1be63eb3347c9b0ded9a,42,51),(0x1454a654e03ce31a1661,42,54),(0x37a0227f4e546bca99807,43,51),(0x56d0f3b19520fcbad8ec,44,50),(0x71bbeb1f1a47008f6f08,45,51),(0x8ef55703aca3def5f77c,47,47),(0x23437cfa648484539ad,50,53),(0x5efa9e2ca25921a65937,50,54),(0x3e5d2238dbd101c75728,51,51),(0x1174e6d98cc4071f3c7d1,54,54),(0x1b85a1c6ccb00ad210e2e,54,55),(0xc7e8136a6f36d5617462,55,55)]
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
theorem conclusion : AffineWireTree.Solves t11307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11307

namespace W113Vega13.C00.N11308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,45002,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x79ffd,0x11011000012,[.raw 2 0x3d75ff7 10 0x133020132012f012d06]⟩,⟨2,0x18954,0x1110010002111,[.raw 2 0x15f7fd5 8 0x136020c04013102]⟩,⟨2,69185,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,57207,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020537053505310530052f0a2c0a22041a041902101915]⟩,⟨2,0x37b6e,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11308.length) := [(11865,0,0),(23689,0,1),(23684,0,2),(23547,0,3),(23486,0,4),(23579,0,5),(23560,0,6),(23536,0,7),(23554,0,8),(23704,0,9),(23439,0,10),(23690,0,11),(23679,0,12),(11853,1,1),(23717,1,2),(23558,1,3),(23671,1,4),(23514,1,5),(23507,1,6),(23493,1,7),(23635,1,8),(23815,1,9),(23330,1,10),(23835,1,11),(23620,1,12),(11913,2,2),(23569,2,3),(23308,2,4),(23633,2,5),(23668,2,6),(23418,2,7),(23435,2,8),(23886,2,9),(23294,2,10),(23747,2,11),(23849,2,12),(11853,3,3),(23573,3,4),(23618,3,5),(23653,3,6),(23569,3,7),(23498,3,8),(23553,3,9),(23687,3,10),(23560,3,11),(23615,3,12),(12405,4,4),(23099,4,5),(23091,4,6),(23894,4,7),(24176,4,8),(23565,4,9),(23557,4,10),(24022,4,11),(22782,4,12),(0x3a89b,4,45),(11920,5,5),(23828,5,6),(23541,5,7),(23380,5,8),(23489,5,9),(23777,5,10),(23331,5,11),(23883,5,12),(11907,6,6),(23503,6,7),(23378,6,8),(23477,6,9),(23781,6,10),(23335,6,11),(23882,6,12),(11902,7,7),(23755,7,8),(23354,7,9),(23811,7,10),(23412,7,11),(23377,7,12),(11949,8,8),(23614,8,9),(23535,8,10),(23762,8,11),(23243,8,12),(12060,9,9),(23020,9,10),(24081,9,11),(23697,9,12),(12112,10,10),(23043,10,11),(23546,10,12),(12085,11,11),(23425,11,12),(0x7d8b60,11,35),(0x4675c3,11,47),(0x1749a8,11,48),(0x2c7f06,11,50),(0x2b4f44,11,55),(12049,12,12),(0xa58bd,12,14),(0x62ec4,12,18),(0x228d0e,12,24),(0x6215b4,12,45),(0x36ad9c,12,50),(0x52d682,12,51),(0x2ca71,13,25),(0x125ad4,13,44),(0xccc20,13,45),(0x4e5a1,13,49),(0xee252,13,50),(82412,13,51),(0x393e2,14,36),(0x37f21,14,45),(0xb83e9,14,53),(0x30ed9,15,34),(0x924e2,15,35),(0xaaa29,15,36),(0x55558,15,50),(25475,15,55),(0x22413,16,34),(0x57543,16,45),(0x2dc9f,17,45),(0x59f5d,19,45),(0x319f5,20,34),(0xd2f78,23,34),(0xf3847,24,35),(0x66b28,24,36),(0xa9bbc,24,53),(367,24,54),(0x380b7,24,55),(7394,25,25),(0x13095f,25,34),(0x70e24,25,45),(0x2fdf9,25,54),(0xab3a7,29,36),(0x38b26,29,53),(39650,32,35),(0x77217,32,45),(0x9eca0,33,45),(6512,34,41),(65892,34,42),(51185,34,43),(0x5088dd,34,46),(0x820cc,34,50),(0x1748a5,34,52),(0x2567b2,34,53),(35221,35,38),(0x145e6e,35,44),(0xb37d5,35,45),(0x3ac58f,35,50),(0x2896ab,35,54),(0x3e33cb,35,55),(26293,36,38),(11975,36,40),(0x2e3a4f,36,50),(0x572f50,36,54),(0x33ff53,36,55),(40884,38,53),(7986,39,54),(81812,42,54),(51067,44,47),(0x22de80,44,50),(88929,44,53),(0x8ba8f,45,47),(0x2f71d6,46,55),(0x1d8a9e,47,55),(0x129d0b,49,50),(0xb5ff9,50,53),(85659,50,55),(0x60784,51,53),(0x1194fe,51,54),(0x20a5e5,53,54),(0x9c84e,53,55),(0x136aa3,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1018,![12,17,24,-3,-15,-4,-4,-20,-7,37,-40,30,15]),(1635,![24,3,5,-40,-12,-6,-6,27,17,-5,-12,-16,3]),(57458,![3,-1,-4,1,-2,1,1,-2,2,-1,0,2,-1]),(756,![1,-5,7,3,-40,17,17,-6,-19,-6,10,-18,24])]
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
theorem conclusion : AffineWireTree.Solves t11308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11308

namespace W113Vega13.C00.N11310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8798649aa92350d4f82,0x1100120111100,[.raw 2 0x17df55f 12 0x137012f012d022408013302]⟩,⟨2,0x31ab20c4918a2320ccac,0x11021000011,[.raw 2 0x3d7dff5 12 0x133020137012f012d022408]⟩,⟨2,0x1ddaa45cf24902c105a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x20cdc1ed531d066b681a,0x110101000120,[.raw 2 0x35ddfdf 31 0x12d02193505320f310a300a2f412c14231e2206200e1a12190813040f641b]⟩,⟨2,0x1138d03868aa9665999c,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x3692918c571710303500,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1370224040133012f012d06]⟩,⟨2,0x2272eebf0c806e28ed54,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x295585ca2a3100572878,0x111021000011,[.raw 2 0x357dff5 12 0x133012f012d060137022404]⟩,⟨2,0xf3760284564686534d2,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013702]⟩,⟨2,0xd5b188b8b8acf82f736,0x1001210111001,[.raw 2 0x1f7757d 34 0x19357d3301963201c830642f01c82c032a062901283224141d01961803c219012d02]⟩,⟨2,0x70e49a7ed824dd3f748,0x1001010111021,[.raw 2 0x1f7757d 31 0x193505320f310a300a2f412c14231e2206200e1a12190813040f641b012d02]⟩,⟨2,0x172da825afc51616f57c,0x1001010111201,[.raw 2 0x1f7757d 17 0x23701330232012f012e0209030d012d02]⟩,⟨2,0x200cf6927be3fbdd9f52,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,0x315688eb460ca76f230,0x110101002011,[.raw 2 0x35ddff5 10 0x130012d012c06013702]⟩,⟨2,0x2766bd1e750cae9808,0x1101210111000,[.raw 2 0x177757f 14 0x1360134012f0601330132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11310.length) := [(0x55c9f91c4100780a67cc,12,29),(0x1fc08f8f5b6b9aa48e10,13,13),(0x160ded9e83c5a7d7e1064,13,35),(0xa73bcf6b3a624f08ac8c,13,50),(0x252b22d5226be3aca8dc,13,53),(0x121c545302ed381bb8b8,14,14),(0x587bb9d6d0c0f220d29c,14,34),(0x9c2bc7a66811ea2b72c2,14,44),(0xe8d8916cdb326dbf820,14,47),(0x339760cef90e8ee9d3b6,14,53),(0x17461310194e3c122d34,15,15),(0x67b9e2a4a830abfa2990,15,36),(0xb33884eefe25678bfa52,15,44),(0x9576e111d46f5010133a,15,50),(0x50339d9656dd2eecef7c,15,53),(0x2aaf47bdaf4e038b7b0,16,35),(0x25b80ffe69b841c28d24,16,50),(0x7141e8e2d47013562abc,17,45),(0x611a78cf4f2d5708660,18,18),(0x74d5290057f680661c2c,18,47),(0x8200e02748815ea50cc8,19,35),(0x19e1d29f4d193d59ae8c,19,55),(0x1ed1bd34c0fff85367e0,22,47),(0x3bba0cc531da03f2f842,22,53),(0x287e0929a8f9a53338aa,23,51),(0x184d77d70dc48bded080,24,24),(0x1cbb0718d47bf5e0f2800,24,34),(0x6b20df42ff330c1ba3f4,24,36),(0x6f19944886b4f3405c,24,42),(0x41679524f2ab39eb76f4,24,50),(0xa60921172e0c122798,25,25),(0xa3acd9e8c8d7d530a50,25,34),(0x9e399482c1fccdf57ec4,25,35),(0x157d0153a11858b80586e,25,44),(0x2c277e0b2a2bbf038f30,25,50),(0x13b01192f25666e1d504,25,51),(0x41c7f11736a5050db9a0,26,34),(0x3daa00323f5cb4ff6cec,26,35),(0x2920fe03403c4fac6220,26,44),(0x1e2d25abdebe42a77b68,26,53),(0x4b210278ee49c87b8904,29,35),(0x95e947b337e8884ed8b0,29,36),(0x2e72024d47d157a9f1e0,29,47),(0x9c0a70973ba0e6c75738,29,48),(0x5750aeca2903a38623d8,29,53),(0xc4b73f5832bb4255c5fa,29,54),(0x86ec526e631e33715cb2,31,44),(0x428ce02db2305f306f14,31,45),(0x18c3df4b4efd9ef42f80,32,32),(0x1da666caef469696933ac,32,35),(0x13be5d4778e61f152a79c,32,36),(0x100f79e68998271116e66,32,44),(0x42a4f4eb17825c251b20,32,48),(0x47b17cccc691d577d6aa,32,53),(0xa3063e005ed6df9bf594,33,35),(0x40eedead87999162c65e,33,44),(0x55acc69082d49e5e802c,33,45),(0x68aea42f0490bf47222,34,38),(0xf8c9e1a6a979f4414e3a,34,46),(0x1e0214a3ab6cec2a3d9c,35,39),(0x1cb07448fd840fadea20,35,41),(0x14af616cbb28ff1c699a6,36,51),(0x419c7d3759b6b074867,38,44),(0x50609ec404eeabed53e,38,45),(0x32bf822662a51b04d24,39,45),(0x373e5ba1c28197bc410,39,51),(0x118d6a8fc2d7894c91b2,40,51),(0x151c26c7b4af8e465f17,41,45),(0x109c0671ff06fcb61409,41,50),(0x149b9445e9b506c346e9,42,46),(0x6c373a9102ae3d18ff,42,51),(0x12149d27f9209d71d8a9,46,52),(0x24949d7dc6e96d7c3e8,47,47),(0x84249e4809b0cfcffcb,49,49),(0x8b61cdbdc04cd25c94d9,50,50),(0x4fdd77b2728429905d2c,53,55),(0xe4901878f58fb0ab5e8c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11310

namespace W113Vega13.C00.N11312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x16518157c23a28699a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x45ac22b15f9751580,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x48cbf71c6888b98446,0x11011000021,[.raw 2 0x3d75ffd 18 0x13302013601350132012d012c0223020b0e]⟩,⟨2,0x196e7e00d3ce4bc4a,0x110101000120,[.raw 2 0x35ddfdf 31 0x12d02193505320f310a300a2f412c14231e2206200e1a12190813040f641b]⟩,⟨2,0x1b055a1c6a65a2b552,0x2010010001111,[.raw 2 0x3df7f55 8 0x138020136020b04]⟩,⟨2,0x1845d96c986b9c212,0x1010010002111,[.raw 2 0x1df7fd5 8 0x138020131020b04]⟩,⟨2,0xddc4031f009fb65f2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x118ec941e351ef3ece,0x1010010001121,[.raw 2 0x1df7f5d 14 0x13802013701360135022302090a]⟩,⟨2,0x8158a4e2c9e7a101a,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x3f95a09d5145d3c24,0x10012001111,[.raw 2 0x3df7f55 12 0x1380131012e060136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11312.length) := [(0x6b5b2842e7bf6d3124,11,17),(0x32435710e744438308,12,17),(0xfedd941212d4b2b8c,12,18),(0xf03a82978fb81bc00,12,26),(0x1183bffd98a8f3ff5c,13,14),(0xfe1c6b3d616b5d9c8,13,18),(0xcd89271082956ce70,13,25),(0x9d81bf3eefee4ab14,13,26),(0x5b6abe24cd217a054,13,32),(0xb3e256531e8694c5c,13,35),(0x61f5256adcfe2ab238,13,50),(0x6fa25994cf84cd7360,13,51),(0x1ad06abfe5743d9560,14,14),(0x9d6316d51c397aa00,14,25),(0xa5306129971b599f30,14,53),(0x3d979f4fed79386a28,14,54),(0x32302ce5ce7046c586,14,55),(0x1e44e26032dfa9aad8,15,32),(0x627c244289570e3898,15,34),(0x3574209ece506a8510,15,35),(0x10d3cf798d74b53900,15,46),(0x22d9815b112389e33a,15,51),(0x4effe36f6e7d2ebeee,15,53),(0x92d8e1ca4ff6ac9190,15,56),(0x116dc8921c95b02774,16,50),(0x98e0a1bde9a5a0833c,17,35),(0x546ab186fe64f12b2e,17,45),(0x31abe1c90470ac4c78,17,53),(0x52ebc47653a1e39cde,17,54),(0x223c838ddbf24e51a4,18,47),(0x467244e7fd4fe83fb4,18,54),(0x35d4bae4fe3f6e06e4,21,45),(0x6c02dbe42b0621fa0,24,24),(0x80cfed84d69ad3b7cc,24,34),(0x4ede2c13b10fa2c240,24,53),(0x17953a02096086a9848,25,34),(0x4b127fbe2970947e12,25,45),(0xb1571cff377071134,25,50),(0x1c11da639a23160d68,25,54),(0x35c2450f20b6b2c118,25,56),(0x252b9fb1e1d18ae6c,26,45),(0x25ee34d1a0df5479e2,26,54),(0xfbcabd36cc71361c00,29,35),(0xd74ebc53db1312d494,29,36),(0x220ad83c776d2cb7e,29,40),(0xbab6f76ad4a4031d6a,29,53),(0x17689a3c8f3273773e,29,54),(0x80a085c2c769bbac5c,29,55),(0x1768a2d27c1f994c20,30,34),(0x131f192d4866205c34,30,45),(0x4dd312cefcf94e9f14,30,56),(0x1f434cd09cd0ad7ee6,31,45),(0x6e48a0f2ed943be5c,32,32),(0x2137417a9da8fa0a0,32,35),(0x62ba702e2e3958034,32,53),(0x474c5776942c76306e,32,55),(0x154b3165ff8b320488,32,56),(0xdc0cd9d8e867ee0638,33,35),(0x1210ec57334bf7b0fe,33,45),(0x3b7a327a0d4aad2c62,33,54),(0x44e5a50c65c386dfbc,33,56),(0x23ed5bd9125b21baa,34,38),(0xd35dbdabf6bf181a2,34,40),(0x6ef001e9b9026ed8,34,41),(0x14578c93b8cf214924,34,42),(0x28e3326813d3b5b4774,34,46),(0x124eecf6d28d96d6174,34,53),(0x1fb0811fa3e3ea2de,35,38),(0xc60076d04af48730,38,53),(0xed5568244d81212c,38,55),(0x3d5fd2d9a614b42ae,39,47),(0x3471b274b9112ea04,39,50),(0x4f42c4925a47e5949,40,50),(0x226ee0aeed42606a8,40,56),(0x3c5005c8996c3f15,42,45),(0x6d82fd2b462bd5659e,44,46),(0x1bbd653cb16972ae4e,44,47),(0x5818df171f094fdf5a,44,50),(0x15895bf310b929801c,47,47),(0x395ce133dc852a2ad5,50,53),(0x2c09b81bf609ef8022,50,54),(0xa96283c15102f44715,50,55)]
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
theorem conclusion : AffineWireTree.Solves t11312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11312

namespace W113Vega13.C00.N11314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2ebd1f4e8765efe1299a,0x11021000011,[.raw 2 0x3d7dff5 27 0x13302143905380f350a32052f052e041904110a0f020d1e0b3217]⟩,⟨2,0x7e972d7a98a10612be2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x353ea07bd3e4b56d3e94,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390204040138012e012c06]⟩,⟨2,0x497b424831629831ec6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x250be41ee1c08a631ece,0x111021000011,[.raw 2 0x357dff5 12 0x138012e012c060139020404]⟩,⟨2,0x9e37dbd7565d9cdb282,0x11011000021,[.raw 2 0x3d75ffd 18 0x13302013801350132012d012c0223020c0e]⟩,⟨2,0xb83c6497ba273513a9e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x28152af5bc72528c6c4a,0x1001010111021,[.raw 2 0x1f7757d 31 0x193505320f310a300a2f412c14231e2206200e1a12190813040f641b012d02]⟩,⟨2,0x191dd16cf49140606a30,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013802]⟩,⟨2,0x118c3c251b218965774e,0x1001210111001,[.raw 2 0x1f7757d 34 0x29337193532334b324b2f322c0129092864220a1d501a018c18281703c21b012d02]⟩,⟨2,0x602197c49fcaeb9acc0,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x1724a47e86b4f3a8f96a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,0x2aef80667723007ea8f4,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x59e8a0938fd3d72d7958,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x18ac1e0fb145ffd83f9c,0x110201010011,[.raw 2 0x35fddf5 10 0x1370204040139020904]⟩,⟨2,0x25733de6fe637d4c41c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x14f5ecb8cabc3c1f620c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13102012e020c04]⟩,⟨2,0x2e58264509317cfabbc,0x1100100111102,[.raw 2 0x17df55f 8 0x132020b04013302]⟩,⟨2,0x3488e67627133d95916,0x100121110100,[.raw 2 0x37dd5df 12 0x1390138012e020408012c02]⟩,⟨2,0x65379b2925a731a6e68,0x1010010201110,[.raw 2 0x1df7f57 16 0x139012d012c022302040a0138020004]⟩,⟨2,0x5ef4fa9ae00821000c8,0x1110010201110,[.raw 2 0x15f7f57 31 0x5390a350a2d0f2c322302200410020f020e140c0a0b1e1701380133013206]⟩,⟨2,0x400cf3d2fb19f51d40,0x1011020001011,[.raw 2 0x1d7ff75 12 0x12c0201390138012e020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11314.length) := [(0x25313dc560ca6cac0f14,13,17),(0x463e97419398fe349d0,13,18),(0x31ac82c7f14f8dcd20cc,14,14),(0x13f7c195a775138e86c6,14,47),(0x178ad8a748d4318c2458,15,32),(0xa945c13124307f770e60,15,44),(0x125211cc0b8b78ed5ee4,15,47),(0x71131a07f0f9c8278a0e,15,50),(0x46046dd9143e8365d4e0,15,52),(0x3122c30cb51e98a920ba,15,53),(0x27c081646a28ae38df2e,16,53),(0x133deaa552d246c8c600,17,17),(0x76c68970ee7c9ae324,17,19),(0x3ebd26e224f95216124,17,25),(0xd8bf9448ed90177c618,17,54),(0x36c84e3fa443c9c14632,19,50),(0x11aed33c855f8313d1ba,20,50),(0x1ef2ef51c4f27c6b790,22,33),(0x2825322267779e79a1b6,22,46),(0x1e2fc46d11956bd9abe8,22,50),(0x1e8482d166ad7d38231c,22,53),(0x2643ddb1cfdaa600b64,23,32),(0x6943ec68417e2787dde8,23,35),(0x3d3c590042bf0e6dd1f0,24,24),(0x1105275cb56d31734410,24,32),(0x84b1fa809813c96f6e32,24,57),(0x1a2567a8322981da294,25,32),(0xf231eaa968a535df50ec,25,44),(0x1294e0755effe8a57b8,26,32),(0x14ee9efa1637d52bfb5c8,26,35),(0x2b8cd1ce1805e28bfdfa,26,50),(0xfcff1898ca95780aab0,27,55),(0xe090b83c237cbd673e,29,45),(0x4f36823443e0cff0a35e,29,49),(0xe34d4eeab0707f9a7ee,29,54),(0xe15d756c6859b07dfba2,29,56),(0x39ab1dbcd890b269805e,30,44),(0x25ae7235d4bc60808758,30,51),(0x6580a42f05ae8f60ad22,31,44),(0x610c5dbf37f93c7dc700,32,33),(0x14f51817511f76075c0,32,40),(0xf92076397545777812,32,41),(0x54e9e2c6e7705ef719a,32,44),(0x237a34f5510692fcc824,32,53),(0x1b4c1733d82e6b1eae98,33,33),(0xedcb70602d910bbc3618,33,35),(0x87a2efcff5195a0abb32,33,44),(0x39996ecd4a2fa5e9bad4,35,38),(0x347d56c13f8d9945e7ca,35,39),(0xd22469db1725ffde78c,35,40),(0x417c8d3d94e91be9d81a,35,41),(0x12487b764c1151b53cbd,38,44),(0x32bb8225f941ec49e6c,38,50),(0x2930b73534aee93c7e17,38,57),(0x63006ae6a50db54d33b,39,45),(0x9e59ce62f5ec8c6299,39,46),(0x1348a07201062f1d09,39,51),(0x827705e0d2d8269e0e,39,53),(0xa0f1aef879720cb9ae,40,50),(0xd4916336ad75f12ba11,40,51),(0x71d4caff155d75c26db,40,57),(0x44bc2940124115e8a52,41,45),(0x208a3955778c6eb0fd7f,41,50),(0x10666db106fe1ea835b7,42,45),(0x80aab6d905a4065c972,42,46),(0xc0ace9f09e0732d9a6c,42,51),(0xd28c1f9d6c24d30d0aa,42,53),(0x8649b0bba14497dded66,47,47),(0x5111502b5c90d063a335,49,54),(0xfceb6201fd01a79bf63e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11314

namespace W113Vega13.C00.N11316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,24049,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x5b2cd,0x11011000021,[.raw 2 0x3d75ffd 18 0x13302013801350132012d012c0223020c0e]⟩,⟨2,0x46606,0x110101000120,[.raw 2 0x35ddfdf 31 0x12d02193505320f310a300a2f412c14231e2206200e1a12190813040f641b]⟩,⟨2,0x2fd00,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a020131012f012d06]⟩,⟨2,0x1ce7c,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13a012f012d06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11316.length) := [(588,0,0),(2010,0,1),(2515,0,2),(2489,0,3),(1023,0,4),(2768,0,5),(1606,0,6),(1923,0,7),(2749,0,8),(1444,0,9),(2910,0,10),(1478,0,11),(2126,0,12),(878,1,1),(2273,1,2),(2183,1,3),(2057,1,4),(2148,1,5),(2096,1,6),(2457,1,7),(2129,1,8),(1718,1,9),(2626,1,10),(1926,1,11),(2022,1,12),(291,2,2),(2194,2,3),(3162,2,4),(2259,2,5),(2088,2,6),(2032,2,7),(2263,2,8),(2795,2,9),(1243,2,10),(1915,2,11),(1412,2,12),(973,3,3),(2432,3,4),(1821,3,5),(2348,3,6),(2192,3,7),(1819,3,8),(2349,3,9),(1873,3,10),(2443,3,11),(2240,3,12),(0x27390f,3,53),(0x46411c,3,55),(243,4,4),(2713,4,5),(1615,4,6),(1856,4,7),(2722,4,8),(1181,4,9),(3255,4,10),(1589,4,11),(2434,4,12),(0x4ff83b,4,35),(0xa93c8,4,50),(789,5,5),(2541,5,6),(2311,5,7),(1582,5,8),(2464,5,9),(1740,5,10),(2672,5,11),(2306,5,12),(904,6,6),(1933,6,7),(2545,6,8),(1834,6,9),(2463,6,10),(1721,6,11),(0x3f8d03,6,12),(877,7,7),(2326,7,8),(2305,7,9),(1851,7,10),(2093,7,11),(2205,7,12),(788,8,8),(2479,8,9),(1746,8,10),(2678,8,11),(2319,8,12),(582,9,9),(3262,9,10),(1636,9,11),(2121,9,12),(354,10,10),(2692,10,11),(2102,10,12),(734,11,11),(1805,11,12),(831,12,12),(53517,12,17),(0x2577fe,12,24),(0xaba4e,12,32),(0x64d2b3,12,35),(19519,12,39),(0x61bd6,12,45),(0x10985c,12,46),(0x5d169e,12,48),(35147,12,49),(0x6b81a,12,53),(0x1d3d37,12,54),(14334,13,13),(0x8cda3,13,44),(0xea62b,13,45),(0xb24c3,13,46),(51017,13,47),(0x2a095,13,50),(0x4da49,13,58),(0x65afa,14,44),(65726,14,53),(71187,15,47),(0x8d4f7,15,50),(81772,15,53),(0xd47c5,15,58),(3960,16,50),(0x2aeb8,16,53),(0x5728c,17,35),(0x10e018,24,34),(0x6410f,24,53),(0x91afd,24,55),(0x8f6c7,25,34),(0x7858c,25,44),(0x1db39,25,57),(0x7b7c4,26,35),(0x154ecf,32,35),(0x9bfc3,32,53),(0x60652,32,55),(68873,32,58),(0xb5376,33,35),(0x2cb83,33,53),(0x20b1a2,34,36),(0x87d4e3,34,46),(0x39e433,34,47),(0x32c44e,35,44),(0x307052,35,45),(0xe3ae9,35,54),(0x105368,35,57),(0x28c37c,36,45),(0xf651c,36,50),(0x18a522,36,55),(0x4dec8f,36,57),(66654,38,53),(80695,38,55),(0xb5638,43,50),(0x70f2c,43,53),(0xc269a,44,44),(0x135cb9,44,46),(0xdf5d4,44,47),(0x163b3d,44,50),(0x6fff1,44,57),(0x7c49d,44,58),(0xf3651,45,47),(0x8f84a,45,50),(0xb4ef1,45,53),(0x2b9f31,45,55),(0x4e5b16,45,58),(26052,46,50),(0x3244f,47,54),(0x63259,47,57),(0x19074b,48,55),(79478,49,55),(0x7c2a3,50,51),(0x78757,50,52),(76816,50,53),(0x12eaae,50,58),(0xe169b,53,58),(69066,55,55),(86805,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3172,![29,1,-22,-9,40,-17,14,8,-17,22,-26,15,-6]),(2474,![6,28,-6,-4,3,-2,1,-25,-2,32,-40,16,13]),(1500,![11,-2,40,-11,-6,-20,14,7,-20,-4,7,22,23])]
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
theorem conclusion : AffineWireTree.Solves t11316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11316

namespace W113Vega13.C00.N11317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x56b162f00414ef157284a,0x11012000011,[.raw 2 0x3d77ff5 23 0x133020f3a05320a2e052d0220021a02180411280c1913]⟩,⟨2,0x653826ce6516017eedfae,0x11011000021,[.raw 2 0x3d75ffd 18 0x13302013801350132012d012c0223020c0e]⟩,⟨2,0x5cb54604a31744f327a20,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x6a4cea17cfb459a91bf66,0x100102111100,[.raw 2 0x37df55f 8 0x13a020204012b02]⟩,⟨2,0x618b65bd2edd111bce5f6,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e02053a053805370a2c02190618020f0f0f]⟩,⟨2,0xf47c0e04f5d27dbea02b2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02013a020204]⟩,⟨2,0xfc5b4b0c8458084fbada,0x110101000120,[.raw 2 0x35ddfdf 35 0x12d0202c03a0f3505320a2f02e32c0a294622081d01f01a1e1902180413060f05ad1b]⟩,⟨2,0x161d3e1c839d596771b20,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0xb5b9d6e07d00b2411eee6,0x110101000021,[.raw 2 0x35ddffd 27 0x1370205360a350f2d0f2c1e230220061a021906180211020d1917]⟩,⟨2,0x1f4483faee53535b8f004,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x1c9821f0229b18da11600,0x1001010111120,[.raw 2 0x1f7755f 27 0x5360a350f2d0f2c1e230220061a021906180211020d1917013702]⟩,⟨2,0x8750ed6a364ef1d84481e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x3a67dc7b6f1d89cbd86,0x100101211000,[.raw 2 0x37ddd7f 23 0x13a0205330532052d1422021802160215020e020d0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11317.length) := [(0xb90a3e2474f344668e560,12,13),(0x568c99cc7b2549a912f00,13,13),(0xbe6d634cedfb6903a7bc,13,16),(0x17331b4687b10869f8094,13,25),(0x9dd5cbdeb48bbff32c4fe,13,44),(0xc49949a565b5b395e3f10,13,50),(0x4965c4a760aa93f730992,13,55),(0x6eee2905efed56c38f9e0,14,14),(0x29595ca5d2e263db0c154,14,19),(0x1e1555541c3b5f10d06a8,14,25),(0x814723bb57b11050a69a,14,39),(0xa1548f26030ffdf7888ac,14,44),(0x2750abeac941b4679ed92,14,47),(0x2d584425b956e4efcb06a,14,53),(0x9185e1049493dc1a8c5ac,15,15),(0x22cc857b1690522b632dd8,15,44),(0x21afd8526ee7dfa2812c46,15,51),(0xa547bba81c200f9617fd8,16,46),(0x1b26ccbdfa7217a98d9718,16,50),(0x53ef992a69dedfb9bb2ac,17,17),(0x175a6084701954c331cdf4,17,47),(0xdfc5a0056de07b6c80030,17,53),(0x41cf141611a9afbeadf3e,17,58),(0xb0a59d096c97029156100,18,50),(0x11c0cb15a8ecfd0773c88,19,57),(0x853457733aa6bf944f6c8,21,35),(0x7f688d5800ade9e6db17c,22,46),(0x1173722f419a419362bebc,22,53),(0x15d6271a2907291a71d324,22,58),(0xc393c8e1fd50c51df3952,23,44),(0xa1afbdd176bdaca27ac24,23,45),(0xbb10154033b48f3d39d0,24,24),(0x1757c531fea5487d1e6de0,25,34),(0x33951ae057aeb11773b7f6,25,44),(0x472538a05d149f56b1c36,25,45),(0x5b2d09696331a2d894b14,25,54),(0x11622a10e42dfa104d7b94,25,57),(0x3d90faa8ae923521a4ceec,26,35),(0xf5946953509f139605966,26,47),(0x205ad189e819b3510d764,27,34),(0xad64ed4eceae81440fc9e,27,55),(0x15b11f56f4e62028ad6096,29,46),(0x15a045ef1ffdb9a29c2aca,29,53),(0x1db69cbc7eb2f240b58d08,29,58),(0x1b888719cf946e0300964,30,34),(0x152253f6a67e45dd001738,30,35),(0xa402072e64f1a49822424,30,45),(0x1561ab44b58a9450c61048,31,34),(0x50b8e469518b16c86bc34,31,44),(0x11d40b7a18b63498c4a34,32,32),(0x21aa8115c532735274307c,32,35),(0x1475b1a76586d1dedc26c8,32,50),(0x1ce5fa557ecd97ee344980,32,58),(0x5eb746d5cd275c75849ee8,33,35),(0x171a9a9c1e453e36935496,33,44),(0x259739e320785a997ed004,33,45),(0x145c6c45b6e622212bc502,33,50),(0x2000e700eb153480165efa,33,55),(0x64ad81edd6c48152484e0,33,57),(0xda2c0dce1d070f3267c30,33,58),(0x4f86de9d28d3c19eca80c,34,38),(0x299d94206b8b1d3ce6006,34,41),(0xde36a7eb84f3aa7e0f26,35,39),(0x10223d3cc02628e60d5a4,35,41),(0x10f2fc106efdce229f0fc,35,42),(0xdd3dc64e79f455fc4d6c,36,40),(0x28d67b1fab52842cd43f8,38,53),(0x14c0c406330c7846b2e98,38,55),(0x198bb08c213bd99b62c9c,40,50),(0x4159597a0eb75b280d5e0,40,51),(0xb9050fd99957c5271095,40,55),(0x3b5fd9e77b1a79bcdf3e,41,46),(0x4333711bf06da3218749,41,55),(0x729861162cb5ba5cbe5c,42,56),(0x260524e82a85a0450e206d,44,53),(0x70be52dfac4fc1116122b,48,57),(0x173ad66c601060332d0b70,50,57),(0x2a4dfdee5208c64672e8e2,54,54),(0x38071901e39d68c246a176,57,58)]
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
theorem conclusion : AffineWireTree.Solves t11317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11317

namespace W113Vega13.C00.N11320
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11320.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x6c09d,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020137020404]⟩,⟨2,0x3a640,0x110201000110,[.raw 2 0x35fdfd7 35 0x12d0201c83301fa3202f73001c82f02f72c032a0c290196241e1d141b02981806b917]⟩,⟨2,0x352d7,0x110102000110,[.raw 2 0x35dffd7 12 0x12d0201360131012f020c08]⟩,⟨2,65497,0x1001210111001,[.raw 2 0x1f7757d 35 0x1c83301fa3202f73001c82f02f72c032a0c290196241e1d141b02981806b917012d02]⟩,⟨2,34995,0x1100102111100,[.raw 2 0x17df55f 8 0x137020404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11320.length) := [(15237,0,0),(29022,0,1),(30117,0,2),(29079,0,3),(29079,0,4),(29695,0,5),(29620,0,6),(30917,0,7),(30553,0,8),(30157,0,9),(29893,0,10),(30123,0,11),(29594,0,12),(15488,1,1),(29615,1,2),(31171,1,3),(30159,1,4),(30349,1,5),(30848,1,6),(28451,1,7),(29111,1,8),(30359,1,9),(29223,1,10),(29747,1,11),(30192,1,12),(15127,2,2),(29516,2,3),(28900,2,4),(29896,2,5),(30055,2,6),(30071,2,7),(30272,2,8),(30931,2,9),(28940,2,10),(29682,2,11),(29494,2,12),(8669,2,34),(15528,3,3),(30790,3,4),(30273,3,5),(30716,3,6),(28483,3,7),(28945,3,8),(29976,3,9),(29616,3,10),(29582,3,11),(30308,3,12),(14576,4,4),(30310,4,5),(31613,4,6),(29307,4,7),(29006,4,8),(30063,4,9),(29756,4,10),(30342,4,11),(30350,4,12),(0x7be28,4,29),(0x1e6ed3,4,34),(0x4ae9dd,4,35),(0x3b24c8,4,45),(0x284ff,4,46),(14977,5,5),(29885,5,6),(29640,5,7),(29650,5,8),(29619,5,9),(30125,5,10),(30027,5,11),(30085,5,12),(14487,6,6),(29520,6,7),(29635,6,8),(28594,6,9),(31027,6,10),(30243,6,11),(30297,6,12),(15595,7,7),(30782,7,8),(30022,7,9),(30153,7,10),(29701,7,11),(29629,7,12),(15275,8,8),(30428,8,9),(29640,8,10),(29908,8,11),(29561,8,12),(0x6fbba,8,47),(15068,9,9),(29716,9,10),(30366,9,11),(29669,9,12),(15100,10,10),(29522,10,11),(30062,10,12),(0x1a2f6c,10,47),(14502,11,11),(29836,11,12),(0xcd004,11,26),(0x2920f9,11,50),(15039,12,12),(0x5791ee,12,35),(13512,13,13),(14783,13,15),(0x1caa3,13,29),(0x79867,13,36),(6521,13,40),(0x3ae6a,13,48),(0x59529,13,51),(30107,13,52),(0x415e8,13,54),(28771,14,36),(0x3562b,15,35),(0x67235,15,44),(0x73cfe,17,34),(0x8af7e,17,45),(0x5b561,17,47),(92009,17,48),(32735,19,47),(0x2588a,20,47),(0x1c95e,21,47),(0x1cd7b,23,47),(0x216b1,24,29),(0xe0cd7,24,34),(0x4cd2f,24,44),(0x20168,24,48),(0x40162,24,50),(44335,25,29),(4026,25,32),(0x72391,25,44),(77693,25,47),(89550,25,53),(87033,25,54),(0x7a5c4,26,45),(79667,26,46),(91531,29,36),(0x1f2ea,29,46),(0x6cd36,29,47),(0x32222,29,48),(0x5a52d,29,52),(0x55aa2,29,54),(0x74514,29,55),(0x2a04be,32,36),(0x2e6bd,32,50),(94681,33,47),(0x1d9499,34,35),(0x3c7c95,34,46),(0x1aa2e3,34,54),(63616,35,35),(0x39af2,35,44),(0x2919c9,35,45),(0x6187d,35,49),(0x68855,35,52),(0x2f4014,36,44),(0x2ed515,36,53),(0xce49a,36,54),(23643,38,44),(0x11c08e,44,46),(0x6d8e8,44,48),(0x40eca,44,52),(0xb2cc2,44,54),(0x46bde,44,55),(0x2b73af,45,45),(0x7e67c,45,50),(0x41ee0,47,49),(0x621e8,48,53),(0x437bb,49,53),(0x46d4a,50,50),(0xeab75,52,54),(88640,53,55),(0x40186,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(499,![26,-35,12,-38,-24,-10,-20,40,28,7,0,0,-15]),(272,![6,8,11,0,40,-5,-36,6,7,-31,27,0,2]),(3262,![1,10,12,15,14,2,2,-40,-12,-1,8,2,28]),(80,![2,-14,-20,-6,26,2,2,14,-4,-40,38,-4,9]),(0x2fdf5,![1,-1,2,-1,1,-2,-3,1,4,0,-1,-1,3]),(2238,![8,-8,-10,-15,21,5,13,-9,-1,13,-13,-40,-3])]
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
theorem conclusion : AffineWireTree.Solves t11320 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11320

namespace W113Vega13.C00.N11322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6bcd25efb6b538185482,0x11021000011,[.raw 2 0x3d7dff5 8 0x133020138022404]⟩,⟨2,0x2b175cd887e36a10a9be,0x10012000111,[.raw 2 0x3df7fd5 10 0x136020131020c020b06]⟩,⟨2,0x2e3aebfb348cd8352360,0x1010012000111,[.raw 2 0x1df7fd5 10 0x136020c040131020b04]⟩,⟨2,0x5f1f88d46b1eeb231f9c,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x76cb9048ad2b57ceb2e,0x10101000112,[.raw 2 0x3dddfd7 10 0x1330132012d06012f02]⟩,⟨2,0xa38de303b15cb6406f2,0x1021010111001,[.raw 2 0x1f7757d 34 0x187370a367d351432282f019b2c082814233a20481a08190c182e0f03811b012d02]⟩,⟨2,0x2e82995d29da0363fc0e,0x1100120111100,[.raw 2 0x17df55f 8 0x138022404013302]⟩,⟨2,0x1750512ce59f6c5d334,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1360222020c060131020b04]⟩,⟨2,0x12f4037097f15a24f94c,0x120110001110,[.raw 2 0x37d7f57 21 0x134020a370f350532042002190211020d0a0c1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11322.length) := [(0x1d8601ce7bde7a36f0cc,13,13),(0x18779b87605e836733f0,13,25),(0x23fb60f398da9454bbe8,13,33),(0x11da5e22c054a31065dbc,13,35),(0x230e0da18b63b9e40452,13,50),(0x2c9d402202ec36375c20,14,24),(0x710e01502ada0628efd4,14,36),(0x65958b7e1046a92daee2,14,44),(0x2b26dbc96967f015118,14,50),(0x1d5d7d6ae010d1937950,14,52),(0xd34ed9ac6eb96b7a687c,15,50),(0x6fe96da70e99e9bbcf92,15,52),(0x954d53dbd1da2e7cafaa,15,55),(0x1a1d57c2c45833281cce,16,46),(0x7428bed5757f72491b8a,16,47),(0x7c277ce25c47ed4e03f6,16,50),(0x1ddf2314f69228ebe75a,16,55),(0x15db2ba10ef27196138a,17,44),(0x903fb44c433bcf8a1af0,17,45),(0x196e981db74814b1b68c,17,55),(0x5079e73ea5b822e3168,18,18),(0x504bbf4ecd1e044b0d54,18,44),(0x41d64c2ef49970d207d0,18,47),(0x1526c6b2b55463216cfa,19,50),(0x5ccb66d291171cb220c,19,56),(0x108f8dfd0fccbeb16c288,24,34),(0x20fecdd61e289035fa62,24,46),(0x1f2d1812e0c38c768d90,24,47),(0x22717d4bffd8e5a19ff8,24,50),(0x423d8c4d17f65784ffee,24,55),(0xc80b115f9c9aeaf9d50,25,25),(0x1baa85ae81faf573f80,25,29),(0x93cccec5b0c5fe40310,25,33),(0x1ab60c33adb2551fd05cc,25,35),(0x14fb4b3af3cc0d2e675b6,25,44),(0x38ccfd398c9ab51e1626,25,53),(0x528868a93a1a6505f612,25,55),(0x61ba494652758c679cc4,26,45),(0x7fbcbb01c6fa1e3596c4,26,50),(0x8488e3fa63b9a5aa894,26,55),(0x2ae6bb5815c50a2a5fe4,29,45),(0x113bd192e1883ae53904a,29,48),(0x652f44e92d70cef94460,29,56),(0x2f8a0221617cc41dec6c,30,55),(0x21d7e1aa81c83011f080,31,34),(0x5d3f9f3fa9a757cc0866,31,44),(0x43ee69d4295cee92abfa,31,55),(0x1adb19e856d693c76e9e4,32,35),(0x1b60a3d0ea8fe5f061558,32,36),(0x117c19e78d5de173557e8,32,44),(0x6aacf4f40869ece14984,32,45),(0x2d4cbede620996c24200,32,48),(0x144f923ead5ff1461d3ac,33,35),(0x79c8e3d1f98bf4354e82,33,44),(0x2cd19d5d4d56dc6e6ec2,33,45),(0x2133623e440936dfbf984,34,46),(0x20d1631c4d99b0ae3d420,34,56),(0x2bcaa378e9fa9579bf58,35,39),(0xce7045a55a740ad1410,36,38),(0xec50139bfbebb71b110,36,40),(0x1861479204b58e53cfa78,36,53),(0x141ee6e2012557c7391ca,36,54),(0x3d2408f63b4486bd6d9,38,45),(0xb540592467673db1ae4,39,44),(0x29bcb9452650e763679,40,44),(0xf0ff85939e5de1e244,40,48),(0x28ded0d0f9d0cd71ae3,40,53),(0xf1ed934351f370cf0a1,41,45),(0xc5d2d5d80db3909842f,41,50),(0xdb0dc650db31c14ac85,42,54),(0x359201671c0a4f0d7f8c,44,44),(0xf126a732dad039a129b3,44,54),(0xd3d100e054ac3ef49c17,46,52),(0x41c0a863eb3214cc94b8,47,47),(0x70d2cff920a90a154eb1,47,50),(0x13a7191e7653bad0faae,48,48),(0x11d19b01224a3c99a8cbb,48,49),(0x77218cb43d3aa1886f88,48,53),(0xbb27d6b90a6c0b28a49d,49,49),(0x6db3758c40ff4fb702a2,49,53),(0xf800d3d0a8d8a2b43d6a,51,53),(0x1096abad427cc211e713e,54,54),(0x42648cce1fca8d465bf3,55,56)]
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
theorem conclusion : AffineWireTree.Solves t11322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11322

namespace W113Vega13.C00.N11324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3014c,0x1110010002111,[.raw 2 0x15f7fd5 8 0x139020b04013102]⟩,⟨2,0x29503,0x10012000111,[.raw 2 0x3df7fd5 10 0x136020131020c020b06]⟩,⟨2,26192,0x110201000110,[.raw 2 0x35fdfd7 30 0x12d0201c3383234193201912f012a08280a1f0a1d3c1a6218141302c017]⟩,⟨2,60799,0x110102000110,[.raw 2 0x35dffd7 12 0x12d0201360131012f020c08]⟩,⟨2,0x30518,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,11937,0x10101000112,[.raw 2 0x3dddfd7 15 0x13801360132012d0209020b012f02]⟩,⟨2,65921,0x10101200110,[.raw 2 0x3dddfd7 25 0x5038502d01273c23322214200a1a0a1916180a156915012f02]⟩,⟨2,0x3b132,0x11011000012,[.raw 2 0x3d75ff7 8 0x133020132020b04]⟩,⟨2,29110,0x120110001110,[.raw 2 0x37d7f57 21 0x134020a370f350532042002190211020d0a0c1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11324.length) := [(1371,0,0),(2829,0,1),(2961,0,2),(2913,0,3),(2789,0,4),(2757,0,5),(2627,0,6),(2950,0,7),(2744,0,8),(2678,0,9),(2857,0,10),(2795,0,11),(2762,0,12),(1396,1,1),(2756,1,2),(2788,1,3),(2800,1,4),(2790,1,5),(2794,1,6),(2771,1,7),(2785,1,8),(2793,1,9),(2776,1,10),(2808,1,11),(2791,1,12),(1161,2,2),(2446,2,3),(2744,2,4),(2862,2,5),(3223,2,6),(2390,2,7),(2883,2,8),(3036,2,9),(2643,2,10),(2790,2,11),(2873,2,12),(1305,3,3),(2834,3,4),(2786,3,5),(3121,3,6),(2518,3,7),(2797,3,8),(2966,3,9),(2753,3,10),(2780,3,11),(2822,3,12),(1435,4,4),(2752,4,5),(2841,4,6),(2764,4,7),(2745,4,8),(2802,4,9),(2823,4,10),(2774,4,11),(2770,4,12),(0x73fa6,4,35),(0x845590,4,45),(1401,5,5),(2727,5,6),(2859,5,7),(2801,5,8),(2773,5,9),(2797,5,10),(2803,5,11),(2804,5,12),(1224,6,6),(3128,6,7),(2710,6,8),(2571,6,9),(2907,6,10),(2807,6,11),(2722,6,12),(1237,7,7),(2846,7,8),(2993,7,9),(2677,7,10),(2769,7,11),(2859,7,12),(1408,8,8),(2758,8,9),(2778,8,10),(2797,8,11),(2797,8,12),(1327,9,9),(2862,9,10),(2797,9,11),(2759,9,12),(1372,10,10),(2795,10,11),(2798,10,12),(1397,11,11),(2794,11,12),(0x28acf,11,33),(0x81444,11,45),(0x13f5e6,11,46),(0x2b9edf,11,52),(0x161e8e,11,57),(1402,12,12),(0x555c4,12,13),(0xc3be9,12,14),(0x1322f2,12,17),(0x71442,12,25),(0x3c0127,12,35),(0x2b56f2,12,50),(0x160f7b,12,54),(0x1f2ce,13,32),(0xd347b,13,35),(0x6f048,13,44),(0x23861,13,47),(0x11c423,13,56),(0x1a31d,14,55),(0x20fc5,15,17),(0x6da04,15,24),(78078,15,26),(69038,15,32),(14068,15,33),(0x68983,15,45),(0x53466,15,46),(0xe0ebf,15,48),(97745,15,49),(0xb5c30,15,55),(0x23afc,16,35),(0x1f834,16,55),(0x1c7965,17,35),(0x211b9,17,55),(0x2ac1a,17,56),(65351,19,35),(0x8e00a,19,47),(8098,19,55),(0xa63ac,24,55),(0x21848,24,57),(90179,25,47),(0x533a3,25,55),(0x10bcea,25,57),(0x47152,26,35),(0x1570ab,26,45),(0x35d98,26,47),(0x8bc91,26,55),(0x65435,32,35),(0x76cde,32,44),(0xe37aa,32,56),(0x92801,33,47),(0x48c36,34,34),(0x3584da,34,36),(0x3bcaf0,34,46),(0x123739,34,53),(0x190a5,34,54),(0x1d60f6,34,57),(0x403deb,35,35),(0x4a6ff,35,49),(0x138b40,35,55),(0x23895f,36,53),(0xcc034,36,57),(2972,42,55),(0xd456e,44,50),(0x1dde6a,45,45),(0xb15e9,45,46),(0x13af9e,45,52),(0x1c2759,46,55),(0x9c151,46,57),(0x12bdb7,47,55),(0x1c70f,47,57),(0x3696c,48,56),(7558,49,56),(0x3df0a,50,52),(0x29288,50,55),(0x1ec3ac,52,53),(0x23bbf4,52,57),(0x65273,53,56),(0x13d4d7,54,56),(0xa0415,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(470,![5,-1,5,-40,-34,17,-28,15,17,7,-15,0,7]),(2092,![15,-3,-40,-26,-1,6,35,-33,6,20,-11,0,6])]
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
theorem conclusion : AffineWireTree.Solves t11324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11324

namespace W113Vega13.C00.N11327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x449f728382ab3c8608fbc10,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0xccc728a5d68da1918b7996e,0x112001000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xa241f978322e43cf58bc62,0x121001000011,[.raw 2 0x377dff5 25 0x13b02053805360532052c0420021904180214060f020d1415]⟩,⟨2,0x31f13da20ebc66dd03d1c2e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x560d461d7460ad57c67648,0x110102000110,[.raw 2 0x35dffd7 12 0x12d0201360131012f020c08]⟩,⟨2,0x51dc2a08a84eac1970bfdf0,0x110101000210,[.raw 2 0x35ddff7 29 0x12d020a3b053714360f32142f052c0a230220021a0a180411020e2319]⟩,⟨2,0x6e3f786fba8f7db21d3b754,0x110201000011,[.raw 2 0x35fdff5 24 0x138020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x32349037236a4fce58a3c82,0x1112001000011,[.raw 2 0x15fdff5 31 0x13b020c04233b14390a3719361e340f331e3014220a20021b0a1a30185519]⟩,⟨2,0x7a72f3cae2bf1a2e5b146f8,0x111001000012,[.raw 2 0x357dff7 24 0x13b0237366932372f01293c24141f0a1920180a0f01a013]⟩,⟨2,0xfb91597f7a699636701296,0x1102011010011,[.raw 2 0x17f5df5 21 0x13a020f3b053805350a3405320a23022008180a11]⟩,⟨2,0xdee0a7685ea902da889986,0x1001010111201,[.raw 2 0x1f7757d 29 0xa3b053714360f32142f052c0a230220021a0a180411020e2319012d02]⟩,⟨2,0x2b4b56d780394bde8b598b8,0x10012001111,[.raw 2 0x3df7f55 10 0x1360203040139020c04]⟩,⟨2,0x1ec0bd7d5addb7429f9bcc0,0x2110111100,[.raw 2 0x3fd755f 31 0x233b14390a3719361e340f331e3014220a20021b0a1a30185519013b020c04]⟩,⟨2,0x4a15145ae2436f6ac518b0,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x1158533019dd6ce2d57f1d0,0x1020110111100,[.raw 2 0x1fd755f 25 0x53805360532052c0420021904180214060f020d1415013b02]⟩,⟨2,0x7f364ee19f070deb4ba2,0x1000110111102,[.raw 2 0x1fd755f 24 0x37366932372f01293c24141f0a1920180a0f01a013013b02]⟩,⟨2,0x89d17c2880e0345aa0d5ac,0x10101200110,[.raw 2 0x3dddfd7 25 0x5038502d01273c23322214200a1a0a1916180a156915012f02]⟩,⟨2,0x4e02734f9124df694cfc6f0,0x10011000112,[.raw 2 0x3df5fd7 12 0x1360201390132012c020b08]⟩,⟨2,0x1d3b54fc6a9fc0b0235c4ba,0x120101110100,[.raw 2 0x37dd5df 32 0x1af3955373c361e35733201912d012a3c234e2016193a0f220e02bb19012c02]⟩,⟨2,0xeb73479c2387210e2c6a5a,0x1021010111001,[.raw 2 0x1f7757d 34 0x187370a367d351432282f019b2c082814233a20481a08190c182e0f03811b012d02]⟩,⟨2,0x523c1098c07dd1cd5db0f4a,0x110210001110,[.raw 2 0x35f7f57 34 0x1340269390182384135019b32012a0228141d2e193418101214111a0e100d02b61b]⟩,⟨2,0x1664b1768292755a541d8d8,0x1001011211001,[.raw 2 0x1f75d7d 14 0x1360131012f020c08012d022204]⟩,⟨2,0x67171b3ffbb8e343edfb76,0x102101110000,[.raw 2 0x37dd5ff 25 0x139020a3b053605340a32052d192c0420041a0618060e1e15]⟩,⟨2,0x3c384817b72cb1c6432d1da,0x12100101100,[.raw 2 0x3ddf75f 21 0xf3b053805350a3405320a23022008180a11013a02]⟩,⟨2,0x1b78d6b0606a4a31c62f1dc,0x1021010001011,[.raw 2 0x1f77f75 32 0x12c0201af3955373c361e35733201912d012a3c234e2016193a0f220e02bb19]⟩,⟨2,0x2b25b3a6dd39baffeb492e,0x1101100111002,[.raw 2 0x175f57f 12 0x1390132012c020b08013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11327.length) := [(0x5286a3f4d0d011f371199d0,13,13),(0x2635f607fa106c9f4ae6ca0,13,16),(0x1177ac50b4a2b9dfb531e38,15,15),(0x4009f2e24b1d6276deaec70,15,16),(0x478571c7c9aba488b7902e4,15,31),(0x2faead6a7e72ec531b07f48,15,33),(0x13421311a2112249508b22,15,46),(0x2a18533051ca87e004dd132,15,54),(0xa79155886fdb95401e2f44,16,26),(0x46b4e0e9166dce50bb94bf4,16,33),(0xd48501821569ff0a5bbf60,16,54),(0x2f571f6bfdea520eae2538,17,39),(0x537d4e5bbbed305c44bd5d4,18,53),(0x7e7772a1edc2574b95f5d0,19,45),(0xb1ad92f1fed9d17979ee3e6,20,54),(0x141f3b962d54d64507684706,21,52),(0x78e82b41022dca029477098,22,50),(0x12d9981efd355402d72067e2,22,54),(0x16f0a054f029efdb405084c,23,24),(0x9c7597ce2423b06bf9a15ba,23,56),(0x1952bd98fe0a3c145b6e0798,24,24),(0x18139fecaa6ecf62741dda0,24,25),(0xa444b1f0fa65c5468d8dc68,24,53),(0xa9b34f9337d3e45e68f6436,24,56),(0x182403423d9d24e265167420,26,35),(0x34c90f655dbe8e0a3ea6904,26,54),(0x6539085e4520f1955275244,27,54),(0x7d82c807d5795057839c924,29,48),(0x11cdab9d15940b84caf3d6fe,29,56),(0x3915048c9f4b51e512bf26c,30,44),(0x9bdcf4a641ba33040a2fae8,30,52),(0x7afde5dc949e56ca90f328a,31,52),(0x55381efd63386bf96fff068,31,55),(0x66f8e3deb9b6a9acd12857c,32,32),(0xe6d030e7259225846f9c54,32,55),(0x462835c0e1216934c48e660,33,33),(0x2f05f90999a4148b8dd0da84,33,35),(0x1561d0f0bbf19bc57fc59b0,33,50),(0xb269f6294024031c44777b4,33,56),(0x52f3645123c26e469099b84,33,59),(0x171a76bc04ce00c96f20efc,35,38),(0x359cc53d648a9ddc059947c,35,39),(0x90cb21eaf5f9ff4907a25e8,35,41),(0x3887e8ef9b640d998940ec,36,42),(0xd8e57c2b483bc94e8bf74d,38,47),(0x2d6c44444a6a54bdc58efa,38,48),(0x51fc0c3ca7e933c1bd6964,38,52),(0x512f8ec2383940bd74487b1,38,56),(0x21027b5fb874f2d057138,39,58),(0x184461df2201fef749889ef,40,44),(0x19c01782d4217ee7b8b2717,40,48),(0xb4d0fffb1b169f6191f4e0,40,50),(0x314f2ec726ae1dacb9544c,40,52),(0xcbfc9bf9504a19055cf238,40,56),(0x149aacb6ac6d1213a044579,41,45),(0x376be59e558a2a8ccc0a60f,41,50),(0x19917a425474add279d5710,41,58),(0x34360ba49cbbefc6c9753c6,41,59),(0x3243eec5a26ec8b233dff8,42,50),(0xf0fc65479cda107b4d903,42,52),(0x1585f170493c3b1b7aee176,42,56),(0x1aaca75e24677cac2172077,48,55),(0x1ae591c73212057f7af92783,49,49),(0x8e05db5b15a384d555bba11,50,50),(0x371f690e80bfb2bf7574b2b,54,55),(0x7793975e16abdcaeb8c8c0b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t11327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11327

namespace W113Vega13.C00.N11328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x11f0d137501c72ef8186050,0x1010012000111,[.raw 2 0x1df7fd5 10 0x136020c040139020304]⟩,⟨2,0x151f54c7fd1f028111ac02e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020133020b04]⟩,⟨2,0x20783c7840df95f2ffaaecc,0x11021000011,[.raw 2 0x3d7dff5 8 0x13302013b020b04]⟩,⟨2,0x3a7d6a1d1da04a1cd278fc4,0x111021000011,[.raw 2 0x357dff5 8 0x133020b04013b02]⟩,⟨2,0x13530b744378258d528714,0x1100120111100,[.raw 2 0x17df55f 8 0x13b020b04013302]⟩,⟨2,0x48a781a427c9bbae5eed67e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x13c6f4caf1a1545ff725644,0x11201000011,[.raw 2 0x3d7dff5 10 0x138020904013b020b04]⟩,⟨2,0xf30884f1ea7f33eedce600,0x1000210111100,[.raw 2 0x1ff755f 10 0x13b020138020b020906]⟩,⟨2,0x9b8d0d06af4e842d12baa2,0x1001210111001,[.raw 2 0x1f7757d 32 0x1c3383234193201912f012a022906280a1f0a1d3c1a6218141202c019012d02]⟩,⟨2,0x146449408609ecbbb297202,0x10012001111,[.raw 2 0x3df7f55 10 0x1360203040139020c04]⟩,⟨2,0x6f6ff4f13a970dd14b5402,0x1010012001111,[.raw 2 0x1df7f55 10 0x136020c020306013902]⟩,⟨2,0x2f5549ccf4d868092bccb8,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013902]⟩,⟨2,0x176457fcee2c9ba333332ae,0x110201000011,[.raw 2 0x35fdff5 24 0x138020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x2a9c1b855264aa89f0e4b24,0x10021000111,[.raw 2 0x3dfdfd5 17 0x13602013b02390134012f012c020c020d]⟩,⟨2,0xce6d9062be745e859f0c8e,0x10201000011,[.raw 2 0x3dfdff5 29 0x138020a391434192f081b061a0e1804130c1102100a0f020e020d4b19]⟩,⟨2,0x111064263da21187a4fc306,0x101102110000,[.raw 2 0x375f5ff 10 0x139020136020c020306]⟩,⟨2,0x5a0d551c5d9db5aeecb1e8,0x1121010001011,[.raw 2 0x1777f75 27 0x12c020b040a3b05390a3705360a3505320f2d0620021902181415]⟩,⟨2,0x999b7c7e5f581af4c77bb8,0x1021010110001,[.raw 2 0x1f775fd 14 0x13b01370135020b08012d020304]⟩,⟨2,0x3188349d9fdc702ea5b2e8,0x110210001110,[.raw 2 0x35f7f57 34 0x1340269390182384135019b32012a0228141d2e193418101214111a0e100d02b61b]⟩,⟨2,0x71ade36ca32006cd940f80,0x121010010011,[.raw 2 0x3777df5 14 0x137020b04013b0135012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11328.length) := [(0x887833fdfa9d297683efa4,13,16),(0x43bad89e6b99d43c449a6d0,13,33),(0x6d5deed580cd5f2fe291e84,13,35),(0x4912ae3dbc71ca5cbdab27a,13,58),(0x2758766f15f2158489ed57c,14,52),(0x43f154fd0bc9a25b33470e4,15,15),(0x69ae16de7b71df76226e736,15,50),(0x9c70ee8931d7bf1f648d32,15,59),(0x461579c0ca76e69c84daa46,16,50),(0x1e80a9471b2e83a02a227dc,16,54),(0x994d17b35b8fb9ad07aa36,16,55),(0x9e0ba3bb47545802ed5f50,17,17),(0x60d01ed4f4359340a6b5d56,17,44),(0xa4402477ac95b8d3bffdca,17,58),(0x1f8e1043f564b97d7c98954,19,58),(0x4c00fd30fb774ff393bec2,22,47),(0x1300a86d7d846a9305224e2,23,44),(0x49eea84bd1eca6db5f80ecc,23,56),(0x4094330983f13389e3f6b08,24,24),(0x20e16e6a81455a83a54a40,24,34),(0x1f60d401bd0db39a4f93e28,24,50),(0xdda6f7c78aed95294dad70,24,53),(0x110b8d0ad945b37282ab1cc,25,29),(0x68799ff31218f4c0639bda8,25,35),(0xb7a1548ebfc76c91d0b1052,25,44),(0xa49a3f1f3125eb3b4a40e74,25,53),(0x1a1a1aaa845f0dd193ab0d2,25,55),(0x12182e9891dd664ce74a024,26,35),(0x11dc006f62b9bd9d540aaf4,26,47),(0x9fd682638cbe41db39977e,26,50),(0x7c50679ae9125387e6a7350,26,55),(0x33fdeade00456dd2593e42a,27,56),(0x5d9f356d49c78f385af104,28,48),(0x729251001fe662ea15745e0,29,48),(0x1f3173ec412960293f19f44,29,56),(0x2080420a88aa1043eb9135c,30,35),(0x25c981d6d0e38363f77d0c0,30,54),(0x329ee233c26e14b61706190,31,35),(0xb97479ae413e08cafd36aa0,31,44),(0xfd4e76ac17ae0eba2c94f0,31,54),(0x11d80dd71b4f72a9c976d62,32,44),(0x2affe140bf12d66100327a2,32,48),(0x4fce102597c20aa6bd73818,32,49),(0x1d9503d8818bb3c5984b20,32,58),(0x58412b8b2fe78ec6e7c55c,33,33),(0x1f6c2a5c8abe52503ac9dfdc,33,35),(0x506b926defd67b9dbbc83aa,33,44),(0x35cefc4f5f10a2d383b5b4e,33,45),(0xb76e57aa63c3eac135f466a,33,56),(0x26136e2472a8af23633e3ba,35,39),(0x1f932380b3116f030ffc8c2,35,41),(0xea554c2e5623b1b129e9b9,38,44),(0x13375ee0fdce826aafed0e,38,47),(0x89a815f33a47f45292e23b,38,52),(0x11cd3407d9e6fc610b0a745,38,56),(0x40d8374b3878037202b72d,39,46),(0x3680a8e31a1bf218924809,39,47),(0x6380fdc0a627ec65435ce5,39,54),(0x103d0ed91fe421bbb39f7bb,40,47),(0x711219b7abd5ecda20d305,40,54),(0xe157c9f0930d26121bb782,40,56),(0x7ba434e52586525e20133d,41,45),(0x5688b7a2cec88c8fcf3cb1,41,50),(0x30a96b396ea1798ce5e8e4,42,47),(0x58951cbed12cd9604bdd53,42,55),(0x5b0c6d82b57adc4b692e83,42,56),(0x61cf69a89a9759a6836bb81,46,52),(0x8de3e4d3824a88de7f25a7,49,49),(0x5766956fa00b66489e8b8f1,53,58),(0xce765f9285c01ffa491dac,53,59),(0x1074ac2f4ad6e2dca3893a75,55,59),(0xe318d25cdd8ac289eee3124,57,57)]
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
theorem conclusion : AffineWireTree.Solves t11328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11328

namespace W113Vega13.C00.N11329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x13c1aeb803dfd6e10f0,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xa3028ed75773945e34,0x110201000110,[.raw 2 0x35fdfd7 32 0x12d0201c3383234193201912f012a022906280a1f0a1d3c1a6218141202c019]⟩,⟨2,0x16f4872c3542152de7d,0x10012000111,[.raw 2 0x3df7fd5 12 0x136020131012f012d020c08]⟩,⟨2,0x2ae9cb8af0ddf960b1,0x1010012000111,[.raw 2 0x1df7fd5 12 0x136020c040131012f012d06]⟩,⟨2,0x19143406914d48b7a48,0x21011000011,[.raw 2 0x3f75ff5 14 0x13302013a012f012d020c02040a]⟩,⟨2,0x243c2018d83fd34fe00,0x110201000011,[.raw 2 0x35fdff5 26 0x138012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x754d5e2cebcbb48e74,0x20100111100,[.raw 2 0x3fdf55f 12 0x13a020404012f012d012b06]⟩,⟨2,0x809cacab33c66444d4,0x120100111100,[.raw 2 0x37df55f 12 0x13a012f012d020408012b02]⟩,⟨2,0x11d0fda4709ff99053d,0x10012001111,[.raw 2 0x3df7f55 10 0x1360203040139020c04]⟩,⟨2,0x6ef1763c3149f8e2a3,0x1010012001111,[.raw 2 0x1df7f55 10 0x136020c020306013902]⟩,⟨2,0x58953c75d4ddb72976,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013a012f012d020408]⟩,⟨2,0x831c914a6a1278d3ce,0x1121011000011,[.raw 2 0x1775ff5 12 0x12f012d012b06013a020404]⟩,⟨2,0x1e7e952b9da0e67f20,0x10201000011,[.raw 2 0x3dfdff5 29 0x138020a391434192f081b061a0e1804130c1102100a0f020e020d4b19]⟩,⟨2,0xc232bb2667612f776e,0x10101000012,[.raw 2 0x3dddff7 25 0x13802053a05370532142f0a2e052d021a02180411020e1415]⟩,⟨2,0x49aa9db31eb40d2fac,0x1021010111001,[.raw 2 0x1f7757d 36 0xa3a01f537143601eb351e325a2f029d2c0e286e2001841a14191418560f05c11b012d02]⟩,⟨2,0x3c0be9e9dbb4be7eaa,0x1101010111102,[.raw 2 0x177755f 25 0x53a05370532142f0a2e052d021a02180411020e1415013802]⟩,⟨2,0x5a02d44daf80b7fe84,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af11013a012f012d06]⟩,⟨2,0x74b5e8bfaa87329916,0x20100101100,[.raw 2 0x3fdf75f 22 0x13a0202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x10bef1eb1bcbb9243ec,0x110210001110,[.raw 2 0x35f7f57 32 0x1340269390182384135019b3201290226141d2e1934182412240e060d02b619]⟩,⟨2,0x2a097b1fa9d4b9633aa,0x10100201100,[.raw 2 0x3ddff5f 29 0x13a020a39192f142e081e061a0e190c1304110210020f020e0a0d4b19]⟩,⟨2,0xef3f4dfe517b26b8ca,0x110100201100,[.raw 2 0x35dff5f 26 0x13a012f012d06012a01290128012701261421141a461901af11]⟩,⟨2,0x9de6311fdf90a2dfe8,0x1021010110001,[.raw 2 0x1f775fd 18 0x13a013901370136012f040c0c012d020304]⟩,⟨2,0x6a311383dfdcc9722a,0x20011000111,[.raw 2 0x3ff5fd5 18 0x13602013a0139012f012d012c020c02040e]⟩,⟨2,0xcc51b94d79b6504f14,0x1001100111002,[.raw 2 0x1f5f57f 10 0x1390132012c06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11329.length) := [(0x7f40284021b9bc9180,13,13),(0x74781f5ccb828df34c,13,14),(0x1bff2f9a0df2f0a41f8,13,17),(0x123c5d236ce4bee3114,13,33),(0x17040409916866fcab0,14,14),(0xbd05d2433c2d0e4df8,14,24),(0x104edff28956a9cc2da,14,44),(0x99f386bc2fb1db7f3e,14,52),(0x2192bdca28d3c4f9b4,15,33),(0x4cb62d40008e9dab4cc,15,50),(0x3c6987f10f0dfd37008,15,52),(0x130c62007a43ffeb46c,15,58),(0x178cb2fa70b7bdd3c4,16,26),(0x93cedcf4a5fa3d3330,16,33),(0x16ecf7a94413cf6e2c4,17,25),(0x20f30ecb801c9db9f2,17,39),(0xb570ae51cc5cd20ea2,17,57),(0x1dea38241b7e40e126c,18,18),(0xc4a55258cf2f3a7032,18,53),(0x267f7789f1d9530abc,18,56),(0x18891983420a867fba,18,57),(0x22f7068d5bee0f66420,19,35),(0xe37b0e9bdfa565d6e4,20,54),(0x3331ddd88570b9c6eba,22,52),(0x16eb0226008c85a1a9a,22,55),(0x2b130127357b01fb51e,23,44),(0x11b364f0fb66eff14f8,24,24),(0x337c1dcf9a03dc66d8,24,38),(0x2f310b4368c16d3104c,24,54),(0x28f2c386c8f5c0564f2,24,55),(0xe32fb9bd2a69d32854,24,58),(0x61073f0d0b0e38324,25,26),(0x37da542301043c144,26,26),(0xeb7315830e4e458d808,26,35),(0x1a2f558e7fb44486632,26,44),(0x124fb6e51188547c20e,26,46),(0x4b52536879c0e93584,26,52),(0x1ad8962174ca7b0a9d2,26,54),(0x9ca2ffdee6e9831c8,27,46),(0x1da152da90a5526f36e,27,54),(0x2728a5e098d1cdf5466,27,55),(0x3127b6e673cb3500b30,28,56),(0x644b7d31cf891c2ade,29,56),(0x17f603d2cc7e143af8c,30,58),(0x4096e183eb928954814,31,44),(0xd68b9b394b868cdefe,31,55),(0xe9fda8bcc8251631f0,32,32),(0x2cc7b9112002712f03c,32,33),(0xf6b45439bafcc59a36,32,52),(0x216b3e29e70c23cc1ea,33,44),(0x6fcf8c69f54ccab72e,33,56),(0xbb735402e8f668957b,38,44),(0xabae63d4ecd11a6fd4,38,47),(0x1998fc34032e3c4d2a8,38,58),(0x2bcaa714cfde320b30,39,45),(0xf478e600026e1595f,39,47),(0x1b4670d4173c42166,40,44),(0x29e18be8acb7dac1b,40,47),(0x2d04a2eb134a3b9684,40,50),(0x44a4c275dbe3c87705,40,55),(0xc58277b05bb4565ce,41,47),(0x240ace3dc23965e727,41,50),(0xc7f1111e17928dc72,41,58),(0xb1e08e2038e8ca633,42,55),(0x201ddb7c563b12bf16,42,56),(0x1263fc2d6e00fad2867a,46,52),(0x6a33d6f0bb21ccf5b3b,53,56),(0x9002c5e42b84352ab21,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11329

namespace W113Vega13.C00.N11330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6dcf6,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020136020204]⟩,⟨2,14206,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x2d2c4,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d020536053405300a2c05220120041a051905041413]⟩,⟨2,88747,0x110201000110,[.raw 2 0x35fdfd7 35 0x12d0201c83301fa3202f73001c82f02f72c032a0c290196241e1d141b02981806b917]⟩,⟨2,51503,0x1102100111100,[.raw 2 0x17df55f 8 0x136020204013302]⟩,⟨2,0x21c22,0x1001010111021,[.raw 2 0x1f7757d 23 0x536053405300a2c05220120041a051905041413012d02]⟩,⟨2,20628,0x1001210111001,[.raw 2 0x1f7757d 35 0x1c83301fa3202f73001c82f02f72c032a0c290196241e1d141b02981806b917012d02]⟩,⟨2,51833,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11330.length) := [(19932,0,0),(40363,0,1),(40222,0,2),(40166,0,3),(40206,0,4),(40321,0,5),(40575,0,6),(40097,0,7),(39960,0,8),(40177,0,9),(40507,0,10),(39746,0,11),(40760,0,12),(0x148794,0,13),(19937,1,1),(39883,1,2),(40037,1,3),(40219,1,4),(40424,1,5),(40038,1,6),(40404,1,7),(40535,1,8),(40116,1,9),(40624,1,10),(40205,1,11),(39881,1,12),(19820,2,2),(40294,2,3),(40383,2,4),(40487,2,5),(40259,2,6),(40265,2,7),(40362,2,8),(39836,2,9),(40873,2,10),(40144,2,11),(39714,2,12),(0x5db18,2,25),(0xd80f9,2,36),(19520,3,3),(39681,3,4),(40261,3,5),(39974,3,6),(40561,3,7),(40627,3,8),(40618,3,9),(40481,3,10),(39744,3,11),(40812,3,12),(0x25dc41,3,34),(0x23c3a1,3,35),(0x746d8,3,54),(19989,4,4),(40223,4,5),(40118,4,6),(40398,4,7),(40379,4,8),(40496,4,9),(40223,4,10),(40020,4,11),(40627,4,12),(0xc97cf,4,25),(0x37327,4,29),(0x22bba4,4,35),(0x14ab0d,4,44),(50997,4,53),(37299,4,54),(20058,5,5),(40234,5,6),(40259,5,7),(40184,5,8),(40422,5,9),(39939,5,10),(40410,5,11),(40384,5,12),(19914,6,6),(40465,6,7),(40669,6,8),(40417,6,9),(40106,6,10),(40533,6,11),(39938,6,12),(20046,7,7),(39962,7,8),(40115,7,9),(40288,7,10),(40145,7,11),(40359,7,12),(19899,8,8),(40139,8,9),(40212,8,10),(40045,8,11),(40587,8,12),(19959,9,9),(40572,9,10),(40235,9,11),(39910,9,12),(19746,10,10),(40711,10,11),(40339,10,12),(19668,11,11),(41036,11,12),(19492,12,12),(0x1b8fa7,12,54),(90126,13,26),(25223,13,29),(6985,13,33),(22085,13,34),(0x96c7c,13,35),(0xa5c66,13,46),(44830,13,48),(0x38b79,13,49),(0x284d7,13,50),(0x614a1,13,51),(0x52d71,14,36),(86909,14,46),(0x2ccff,14,50),(31046,15,25),(0xae1e1,15,44),(0x36d75,15,46),(0x2e2e6,15,48),(0x2260e,17,50),(0x6a52b,17,54),(304,18,45),(0x1a3f5,19,45),(0x201983,24,34),(0x41837,24,46),(0x68ffc,24,47),(0x4b08c,24,50),(81551,25,32),(0x7929f,25,34),(0x2e8e9,25,35),(0xa9d2a,25,44),(0x35c38,25,45),(0x29309,25,50),(0x45ac1,25,53),(0xbf812,25,54),(77350,29,32),(0x4ca1d,29,36),(28519,29,45),(57790,30,45),(0x16ad10,32,36),(0x60f94,32,44),(47933,32,48),(0x20cfb,33,53),(0x5b776e,34,46),(0x51592,34,49),(0x408c4a,35,35),(0x1ab094,35,36),(0x1a2715,35,44),(43057,35,45),(0x83cea,35,48),(0xfcc4d,35,49),(0x2ba75a,36,44),(0xaa5c2,36,53),(0x4a183,36,54),(18033,41,45),(0xb6bda,44,44),(0xfc086,44,46),(0xa4955,44,51),(0xca85d,45,46),(69802,45,48),(0xf71a2,46,50),(0xb06b5,46,54),(0xc1d31,47,54),(0x7842d,48,50),(0x20081,48,54),(0x3c71b,49,50),(0x53dc0,50,50),(404,50,53),(0x1330f6,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(948,![21,-15,6,-40,-19,-3,-33,23,33,20,-9,12,-8]),(1373,![8,24,34,16,1,-17,-1,-3,-8,16,-40,23,10]),(468,![16,-7,-12,25,14,2,-7,1,7,-11,-2,28,-40])]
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
theorem conclusion : AffineWireTree.Solves t11330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11330

namespace W113Vega13.C00.N11332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2191f79f8370a6,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013502]⟩,⟨2,0xe0c1b968357b3e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224040133020b04]⟩,⟨2,0x8633e7ed66abac,0x110101002011,[.raw 2 0x35ddff5 10 0x130012d012c06013502]⟩,⟨2,0x1307753a2bb46a4,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xf659fdc2c4ba22,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201350130012b06]⟩,⟨2,0x2372b735880913c,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,0xd99cf4c70d12ba,0x111021000011,[.raw 2 0x357dff5 10 0x133020b040135022404]⟩,⟨2,0x10926baee75bb1e,0x1001010111201,[.raw 2 0x1f7757d 15 0x13501330132012f0202020b012d02]⟩,⟨2,0xb247c65a80831c,0x2000110111100,[.raw 2 0x3fd755f 14 0x1350224040134012d012c020b08]⟩,⟨2,0x1090d189a1cb06c,0x1010012000111,[.raw 2 0x1df7fd5 18 0x1350134012e012d012c02240c0131020b04]⟩,⟨2,0x2f9f08fe7734f6,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x502599caff9944,0x10110201110,[.raw 2 0x3dd7f57 18 0x1350133012d0224022202030c0134020b04]⟩,⟨2,0x798f08caa1790,0x10112001110,[.raw 2 0x3dd7f57 16 0x1350133012d022402030a0134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11332.length) := [(0x9b606c301b9b498,4,4),(0x12c59d790c376f4,4,13),(0x339516d0a4cf040,4,33),(0x7e63ab5125d50e4,11,26),(0xbcf48bfdc7fb5c,13,33),(0x170ef4adb1fa18,13,34),(0x65c23eeb50928cc,13,35),(0x3302df2c992d336,13,50),(0x1e70ee4dc755040,14,34),(0xe863c1c7bed4e6,14,44),(0x4513dfb41fafbd4,15,34),(0x60b884aa4254f44,15,36),(0x4653e5042a02afa,15,44),(0x91ff5fb26cc3428,16,35),(0x1b82b854a31e124,17,34),(0xf9a423a0228992,17,44),(0x3a41c12894a842c,17,45),(0xd6f8e0c3639880,18,45),(0x3932fcd7b77315c,18,47),(0x2cb628f4760890,18,52),(0x11dc51aaaeb908a,19,45),(0xce6180a4c1f7dc,19,47),(0x17ccd683a2f73c4,19,52),(0x5ad3db764d4f6a,23,52),(0x113ed6983093bc8,24,24),(0x91ae271e97f9034,24,34),(0x21b9ee16f18d7a8,24,46),(0x5c968872f888b30,24,50),(0x1c2666710b0c10,25,34),(0x8686eef47d012c0,25,35),(0xcc57f2166a8b21c,25,44),(0x33d1c01764885b8,25,45),(0x344b172f3c12c8a,25,52),(0x35d925527b24c28,26,34),(0xa37c9b4813b92,26,44),(0xbe3a0cd8cde050,26,45),(0x2ecee323b323124,27,36),(0x1abb620b23ea45a,28,45),(0x2227b538aef45f2,28,48),(0x8ebed47cd285270,29,36),(0x5fc6c8a0a5c5c8,29,47),(0x502f199625ff100,29,48),(0x24d40bca18784a6,29,52),(0x539e2ec7dbe4bd8,29,53),(0x1e120249050cafa,30,45),(0x1e58d7ec27c0244,31,34),(0x6a2f046d72b4492,31,44),(0x172f77687b2954e,31,52),(0x790e9af9e926f24,32,35),(0xf194e103b81d7bc,32,36),(0x27ffd91d55d648e,32,44),(0xcb469a5bac81efc,33,35),(0x604b5100ac65992,33,44),(0x5259d79bb4ae1f4,33,45),(0xc289cd27edbe170,34,53),(0x6d0d62b552b4962,35,48),(0x30803b30cfce8b0,35,49),(0x6d03c442fbc4ffe,36,46),(0x1243c8dcac7a3bb6,36,50),(0x4992168df46b66,38,44),(0xb15cc6b7ffcc1,39,45),(0x32c912d5e652c6,39,51),(0x1699fa3edf13dd,39,52),(0xac6a9954314fb,40,51),(0x8cc7847b6c74ac,42,46),(0x165188a89bd1e9,42,51),(0x3742bfd2a009a13,44,50),(0x2ca2930ce0a5bf,47,47),(0x15ace21a9eaf728,48,49),(0x5d4890d9a326512,48,51),(0x12c79f4c11c6d5,48,52),(0x64a62f8bae34a5c,49,49),(0x33fdc6a3cd71e3f,49,52),(0x3b798b4fbf48a6d,50,50),(0x10deb92b6942c06,51,51),(0x29ba6db08c7bb77,51,52)]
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
theorem conclusion : AffineWireTree.Solves t11332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11332

namespace W113Vega13.C00.N11336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x11851bae0150c63ca5b4a,0x11021000011,[.raw 2 0x3d7dff5 8 0x133020138022404]⟩,⟨2,0x1fb113f716151782cb48,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201360222020306]⟩,⟨2,0x731b4be6e74b21640af2,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x2ce131473b33eca66b38,0x11201000011,[.raw 2 0x3d7dff5 31 0xa3728350f3419330a320f31192d142c0a22041d0e18021632190138022404]⟩,⟨2,0x6c04626491b1e2503614,0x210101000011,[.raw 2 0x3dddff5 6 0x13502013802]⟩,⟨2,0x2c9ec69b168224b27db8,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x28537c6bc27fdce5c01c,0x1001010110021,[.raw 2 0x1f775fd 10 0x136022204012d020304]⟩,⟨2,0x61e06bb67aca8861a01a,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x6a6e813f8f98e323ab0,0x1001010111021,[.raw 2 0x1f7757d 10 0x1360222020306012d02]⟩,⟨2,0x91dde246b042b4d0ea0,0x1021010111001,[.raw 2 0x1f7757d 27 0xf34143305320a2f142c0a220620021d021a0218080f1e17012d02]⟩,⟨2,0x6d4cf1c3a5dd4cc2fd14,0x1001010111201,[.raw 2 0x1f7757d 10 0x1380133013206012d02]⟩,⟨2,0x4b06abbf88309e250e7c,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13602012d0222020306]⟩,⟨2,0x130ce341c51ae9b54fbe,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x139f0f4695aafab2ab02,0x1001010111102,[.raw 2 0x1f7755f 10 0x1380133013206013502]⟩,⟨2,0x284ca2998efb64b432fe,0x1100210111100,[.raw 2 0x17f755f 31 0x1380224040a3728350f3419330a320f31192d142c0a22041d0e1802163219]⟩,⟨2,0x12ce00d87036607966d8,0x1100102111100,[.raw 2 0x17df55f 14 0x1380134012d022402030a013302]⟩,⟨2,0xd8a926475539c2ceabe,0x100112111100,[.raw 2 0x37d755f 16 0x1380131012e0224080134012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11336.length) := [(0x21a3e806f4b0dbe03a54,13,33),(0x3a79dabb1a639a64dc5c,13,44),(0x154be92d98c91a5794fca,13,50),(0x36a4cb78a0989799b2f0,14,24),(0x94fc6597d25893aadb64,15,15),(0x35ee689c6d0c80854934,15,26),(0x18246f5498b2a22a1f078,15,44),(0x13d884da07e83f628297e,15,50),(0x623057b99c013f0eea68,15,54),(0x75e215fb604e56de4e00,16,35),(0x59a07fa41b039b22f5d8,16,44),(0x5d63267ab188b4acebee,16,46),(0x8afc4496743f48ee0224,16,56),(0xd4ad80a1b2dfc5aa77ea,17,44),(0x142b44138c04f2d9a3f4,18,34),(0x39ed98a3db0683a7eb9e,18,44),(0x849f09466f231483585a,19,45),(0x5aa29972a416fc22cb60,19,56),(0x2da4690e89ccd88103b2,22,46),(0x609040715bff0f0a8518,24,24),(0x1a762604deb60c235170,24,42),(0x243898d96a7fff27f037c,24,47),(0x359a689d838c0502cc3c,25,32),(0x27a92394d3536668ad268,25,35),(0x4c38b72223675d3af03c2,25,44),(0x5c6ea9c6c06c1dd6de6,25,45),(0x3a4f297326fe842cdb32,25,51),(0x18d61906db2569e38294a,25,52),(0xd5fdff3c43298961b808,26,45),(0x140adc4bd75e68d557a8e,26,52),(0x1aded497d058cdf233fe6,26,56),(0x120b8ff4806cc10f76ba6,27,53),(0xce1041d1f5bf88549c98,29,45),(0xa0d398de2e1a03365c4a,29,47),(0x1a6fa3c1e466b4328ed48,29,48),(0xa47573a0241f1f60cd46,29,52),(0x1a104078f9a799f1dc068,29,54),(0xa4aa9b6fca17d347d8ca,29,56),(0x11f4db5a76504bff117bc,30,35),(0x2070ef96f7cc54f28ad86,31,44),(0x15866a9024fa39db2d62,31,51),(0x2cb438234dfe33c31088,32,32),(0x2596b74ca093672df7fc,32,36),(0x2f96a4eaa8ce97a745d6,32,44),(0x3023146b8b65d5a2fc12,32,48),(0x61a01e60ce68c6d040e8,32,49),(0x753327895b5a65afadce,32,54),(0xc5b9595a6b3e65eae54,33,33),(0x5807e91c97752596eabcc,33,35),(0x20e46ffa95b47166b723c,33,44),(0xea1b737abdf8e9cdad22,33,45),(0x6e0d8495e60c2cdd770a,33,50),(0xe86c099c4b0deb1124cc,33,52),(0xa55c284280ffcf30bfee,33,53),(0xab3c17c5b1d2c089ad0,34,40),(0x44f465a52d65d70f9448,35,39),(0xc6df5c8d66245bf0bca,35,40),(0x3bf1011e0144f1560ed6,35,41),(0x43b79406a399db9e6c,38,49),(0x3bd056ed37c46dbec4d3,38,53),(0x23552d027f17b16eafbd,39,45),(0xbc86a23a1e418239bcb,39,51),(0x4b9cb1186875685456,39,56),(0xeb76c727d1f65ab2689,40,51),(0x1ab95b4d46285b0727e0,41,52),(0x2806592c8651175a9973,42,46),(0x1c3e7408629908aace9,42,47),(0xcfd20154da8af5ef2128,46,51),(0x1543f441331bd9c2a48cf,47,47),(0x316848e086dbdfb2664c9,47,55),(0x28f91c3b23ba705c26452,49,49),(0xe21d80e064540f11f2aa,49,52),(0x8eb124bbfe404f8be936,50,50),(0x2c833cf91b3e9c285b4f1,54,55),(0x6dadfb7c16c8a4ccb395,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11336

namespace W113Vega13.C00.N11339
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11339.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x91222393b1274229cba2,0x110101000210,[.raw 2 0x35ddff7 23 0x12d02053a05340532052f0a2e052c0220021a06180f13]⟩,⟨2,0x1531ceb69506ab01f82b6,0x112001000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xa23d982ec7b565284c20,0x121001000011,[.raw 2 0x377dff5 17 0x13a020538052b0220021a0218040f0a0d]⟩,⟨2,0x8edcd89c1c2afe174e24,0x111001000012,[.raw 2 0x357dff7 21 0x13a0205380a32052f052e021f02190418020f0f11]⟩,⟨2,0x640b334dc57b15fe9c7e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x66f4aba4f50fe5d9cb6c,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13602012d0222020306]⟩,⟨2,0x3647756e2a3612eb44e2,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040136022204]⟩,⟨2,0x50470e070a9fdb15b50a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0xc9b4470a49d063d192f2,0x1001010110021,[.raw 2 0x1f775fd 10 0x136022204012d020304]⟩,⟨2,0xe118991fcdc58ba07c,0x1001010111201,[.raw 2 0x1f7757d 23 0x53a05340532052f0a2e052c0220021a06180f13012d02]⟩,⟨2,0x6ee68c6e9307388751ec,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0xacd4acba41ac94038056,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x649cf8e72c9f0aa63a8,0x110201001011,[.raw 2 0x35fdf75 23 0x130012d012c0605350534052e052d0a220818020d0a0f]⟩,⟨2,0x11e7bec36c18eba93912,0x12101000110,[.raw 2 0x3dddfd7 25 0x53905380537053405330531192d052c081802161415012f02]⟩,⟨2,0x22990710a5c5377b439c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x3d8e732627d5a65cdb0,0x10201001011,[.raw 2 0x3dfdf75 23 0x138020304053505340a2f052e0f2d0a220818020d0a11]⟩,⟨2,0x68cbad7b2f8823d6420,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c02053a05350a340a2e0a2d0a220620021d02190618040f1417]⟩,⟨2,0x375a7acf8ef572e27bba,0x110100100120,[.raw 2 0x35df7df 10 0x12d0222040136020304]⟩,⟨2,0x17bf451fcbdb2b4f9b48,0x110100101120,[.raw 2 0x35df75f 10 0x12d0222020306013602]⟩,⟨2,0x36cf7304a301125ff156,0x1102111000,[.raw 2 0x3f5f57f 8 0x13102012e020c04]⟩,⟨2,0x45b2205ab21296619ff8,0x110110200110,[.raw 2 0x35d7fd7 12 0x12d02220207060134020304]⟩,⟨2,0x456e9d3308d54295c0f4,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13402012d02220207020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11339.length) := [(0x46121462e629898fe9c2,3,39),(0x1141d86dc65274141570c,13,13),(0x4c1ad91bef243b9ae24,13,15),(0x7251ee51865fc8be1798,13,33),(0x11daee13c03667a483388,13,50),(0x44ebad1b4b92df8437e4,14,33),(0xc9548812fb49dd5f34fe,14,47),(0x1e96d6d7d8fa9decde1c,15,15),(0xcd5c299fdadc88cc9b54,15,16),(0xd575b888c4865086d742,15,46),(0xe8a681578d7730d45e3e,15,50),(0x3443d0fb62f3c51e7d30,16,32),(0x3e1e37eadb370aea61a4,16,33),(0x41567c7758846edcbfa0,16,46),(0x3a2bd9fa6b27b1891078,17,17),(0x53a215ec871b4639728c,19,50),(0xf948c4bd39551131bea6,20,46),(0x37e6e720ef66a1888bd2,21,47),(0x312f807e2e47cfc96b20,22,26),(0xc9548812fb49dd5f34fe,22,54),(0xba7e3d07a1a204c07080,23,24),(0x18b6665a6982289299e1c,24,24),(0x1dba3f754bbd648f992e,24,42),(0x17a7d350fbfc418f5e4e6,24,52),(0x16e8aad59ed865030c2ba,24,56),(0x2b8d9616e626f680e9a0,25,32),(0x3a1337a1a232aabe924,26,26),(0x267c0ee929c5b69499244,26,35),(0xdfe2caec3e6475f6d460,26,52),(0xd6cb0e234cb83b457a86,27,45),(0xac538f44a220c55c6d7a,27,46),(0x1dd7240a504b6f755606,27,53),(0x2e25b3a88f938e8f38a4,27,56),(0x649e22b428a0dbe11c56,29,46),(0x81c7c99516aed4c8ab30,29,48),(0x25d9335631ff53e4d4976,29,52),(0x243e62ad777aa47737de,29,53),(0xfcef3b05848bef153ee8,31,44),(0x1272521265dabe56585be,31,58),(0x9558bc4f3092de82260,32,32),(0x4278feb4e2517a602944,33,33),(0x84b70fc4af3c1337fa28,33,44),(0x21283cf1d902502193dc2,33,50),(0x1c63b75ba2782a7abb09c,33,53),(0x74b72d75d556851024be,33,58),(0x18ed68cf559e8d311eb2,35,39),(0xdcff6294341628995e3c,35,41),(0x979f58cf5724ea7614,36,38),(0x40309dd9b57007309538,36,40),(0x5e84b6da3398dc03dd7c,36,42),(0x41723bdfe9f4dabfb33,38,45),(0x19f4dec5a4bd836f9713,38,48),(0x4155870bc53a553adc64,38,56),(0x642a58ac97e4caed5eb,39,44),(0x1cede3af7476f308f551,39,45),(0x275665ae420e13671c3e,39,58),(0x20d0b2bd8c013cb165a9,40,48),(0x84254a66ce29f8725ba,40,50),(0x20e563fafb6b8a6a1c84,40,56),(0x14f7b1dadc4c8a9f99b5,41,44),(0x35875fb8f73daeee3a87,41,45),(0x187e67a38028bc26a49c,41,50),(0x2444ac97299617fe767a,41,52),(0x36e668a49fd0c4f1b1f,41,56),(0x4ebbdb558228a266faa8,41,58),(0x19507123d6cbd87ba555,42,44),(0x120dfa273edff59bf48d,42,45),(0x2ca465088f94e72f8beb,42,46),(0x58ed157dff72bd4f9ac,42,47),(0x1942bc051d2d1f9e26217,49,49)]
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
theorem conclusion : AffineWireTree.Solves t11339 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11339

namespace W113Vega13.C00.N11340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x96d0926fdaf08170752,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xa636a98a0114c1bf82e,0x11021000011,[.raw 2 0x3d7dff5 10 0x13302013a012f012d06]⟩,⟨2,0x60b4fff40e6c857eede,0x111021000011,[.raw 2 0x357dff5 10 0x133012f012d06013a02]⟩,⟨2,0x1183aa14cee89b094be,0x11201000011,[.raw 2 0x3d7dff5 39 0x4bf3802c5377d353234323301fa3102932c082a022732226e1d01a018078419013a012f012d06]⟩,⟨2,0x198df2da393c9f2f5f6,0x111001000211,[.raw 2 0x357dff5 6 0x13702013a02]⟩,⟨2,0xb1cba96bc5df60ec6,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x8510b26d4d96f8935a2,0x1010012000111,[.raw 2 0x1df7fd5 18 0x13a0134012e012d012c0a0131012f012d06]⟩,⟨2,0xa8bb4596627837e30d6,0x111001020011,[.raw 2 0x357dff5 6 0x13902013a02]⟩,⟨2,0x40a2445c60a1eff4802,0x2111001000011,[.raw 2 0x357dff5 12 0x134012f022d012c08013a02]⟩,⟨2,0x37ac08a2ef2b04a0d3c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x4888821260404a40872,0x1001010111021,[.raw 2 0x1f7757d 10 0x1360222020306012d02]⟩,⟨2,0x314fba4bf28179a3260,0x1021010111001,[.raw 2 0x1f7757d 32 0x233905384b346e3323322d2f6e2c012846221e200c1a10182c0f01b41b012d02]⟩,⟨2,0x3cf52c9929a06695c4c,0x1001010110021,[.raw 2 0x1f775fd 10 0x136022204012d020304]⟩,⟨2,0x978e77ba5259ee53c9e,0x10201000011,[.raw 2 0x3dfdff5 31 0x13802462f2d2d0221041e041d0a1b061a201802130c110610080f040d691b]⟩,⟨2,0x2bdd3a492dc92990a52,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x2ff6fc6a6f467242b4a,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13602012d0222020306]⟩,⟨2,0x85014158acec6d1bbb2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a020133012f012d06]⟩,⟨2,0x1301b0210f491cbef6c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x35770242dbc6a0b6694,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040136022204]⟩,⟨2,0x2ac18d48ddc44c289f0,0x1000102111100,[.raw 2 0x1fdf55f 16 0x13a0134012d0203080133012f012d06]⟩,⟨2,0x8f5efd019017af352a,0x20101000011,[.raw 2 0x3fddff5 23 0x138020539052f052d052c0a2302200418020f020e0a13]⟩,⟨2,0x3fb7cbf9d244eb176c0,0x110110200110,[.raw 2 0x35d7fd7 12 0x12d02220207060134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11340.length) := [(0xce857d38081a5282748,13,15),(0xcdc143f44f263a96dd0,13,35),(0x3fd2e60d17c71d0f814,13,50),(0x15cc77d1c3b5ab54c860,14,44),(0x38defad87ee612a71dc,15,15),(0x1c3a4bed9a13ef4d98c,15,26),(0xfa7f2663e5415392cc,15,33),(0x53f24cf788676c435f8,15,46),(0x2909ca523fe4b76af2ae,15,50),(0x274ffae8cf8ea52a36a,15,54),(0x3d7d21f5852dd961aae,16,44),(0x151f26f1f1f22758fea,16,57),(0xafb20e58e4de2f8568,17,18),(0x55a93bb529f9c852cbb,18,44),(0xb261cc527000ca49bd8,18,49),(0x146ed36d567831a2231c,19,52),(0xa8781a0e2f534951f44,20,46),(0x2f8db5284f509daa04b,21,44),(0xaa7b44ef6e6733beec,21,56),(0x144da53023f8dd9b7ab8,23,56),(0x17a2311d02b156dc493c,24,24),(0xfebbf4ef4db9173822,24,42),(0xab1a2aa2d62f00adaa,24,50),(0x3ec260406e56e28b19ad,25,44),(0x16c37d0f4f657b7475ca,25,52),(0xfb1f74ac17fd9f348,25,55),(0x22b9c10c840d6d73c398,25,57),(0xf6078684605d61e470,26,47),(0x8c5532753be8ace4fb6,26,50),(0x18742293b78497f11880,26,52),(0x4c3299230fbb95ed0b2,27,45),(0x90dc628e547c4b0358c,27,46),(0x14a1e42d6209296d2e44,27,56),(0x1c51c351fa14ad37ad5e,29,45),(0x2313148148c913ff06cc,29,48),(0x54c5c6b0fd3818c2ee0,29,52),(0x4108194d1bb522d0a848,30,35),(0x1d6fda101110b4590b03,30,44),(0x7197e069f1588a3250,30,52),(0x8ee2771d569508f14c4,32,35),(0x121021e0bfa70f5ccc5,32,44),(0x50b040e7f2f6a5f442ec,33,35),(0x3ac790f2ff3347f38af4,33,44),(0x144da4da8ad5510bec20,33,45),(0xf4a3dea6ffff1609554,33,50),(0x295dbd5ef45ece58952,33,52),(0x28e038da79d1e941a356,33,53),(0x1352fd9ebd46c27b75b4,33,57),(0x23fa6b956f1ab044afa,35,39),(0x87d0769fe88e1e7030e,35,41),(0x84adb554a51e57e20,38,46),(0x167c2b695ea4d0e55e9,38,47),(0x1d81126bfa5fe229d34,38,48),(0xdadc59dd8392f2668c,38,53),(0x2f980e6a9dbc25b6c9c,38,56),(0x367f686fb6029560fb5,39,45),(0x1eb429d87e2aeba9604,39,47),(0x1f85015d86dc3fd16f,39,52),(0x24000cede29e0e62c57,39,55),(0x1454b5cc90ff9f95261,40,44),(0xabeb749000783e1826,40,48),(0x33ac5d6a47311ebc23,40,54),(0x758442c300f4d487a4,40,56),(0x721687bfc74181ae22,41,56),(0x3b0113256c5516ecbb8,42,46),(0x9901fb6a5966d34924,42,56),(0x320a35c908ef26041a8d,49,49),(0x4307172cc0b72dfea69,49,52),(0x21dd152242823575af5,50,54),(0x57473082967ae87aafd5,54,55)]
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
theorem conclusion : AffineWireTree.Solves t11340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11340

namespace W113Vega13.C00.N11341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x114b9809017c9d4f84fc4e,0x11021000011,[.raw 2 0x3d7dff5 10 0x133020139020b020406]⟩,⟨2,0xa8b4b295304eae84944f6,0x111021000011,[.raw 2 0x357dff5 10 0x133020b040139020404]⟩,⟨2,0x65b211d79768403591a78,0x11021010011,[.raw 2 0x3d7ddf5 10 0x1330204040139020b04]⟩,⟨2,0x17c59925984efb97fb8ff0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x7340810f0a81e9800b0de,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x3f8673cadb71bd7929956,0x1001210101100,[.raw 2 0x1f7775f 39 0xaf839058a376434643301af3102c52f01e12c032a1127642201be1d02de180bc3190135020404]⟩,⟨2,0x689d0dd043fdd04e6925c,0x2111001000011,[.raw 2 0x357dff5 14 0x134012d012c020b080139020404]⟩,⟨2,0xaeaa45c58c89d1a439d70,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x199645b8f5640aa3757cca,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390204040133020b04]⟩,⟨2,0x59b1480d62b92bc665d8e,0x1101012010011,[.raw 2 0x1777df5 27 0x136020b040f3905380537053405330531052d052c082002161415]⟩,⟨2,0xfc893fbd2a12f511bd342,0x1101010101102,[.raw 2 0x177775f 12 0x1390137012f060138020404]⟩,⟨2,0x153fc66a2280f7d523635a,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xd43496ff2d61f36fe4068,0x10201000011,[.raw 2 0x3dfdff5 31 0x13802192f0221041e041d0a1b061a201802130c110610080f040d5a0b691b]⟩,⟨2,0xa0263481defdc823b80e8,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x59e466d92a2d444b6c440,0x1001010210011,[.raw 2 0x1f77df5 37 0x13602220402f73902ac3701c83532311930322f4b2c0328072701962301d2200a1c04f119]⟩,⟨2,0x618d8a8f6012803d47c66,0x1001010110021,[.raw 2 0x1f775fd 10 0x136022204012d020304]⟩,⟨2,0x4ec2d689502f209c5224c,0x1001210111001,[.raw 2 0x1f7757d 17 0x5381935052f01280a1a0c181e0d012d02]⟩,⟨2,0x1d553405f5a6ea7a7b696,0x1021010111001,[.raw 2 0x1f7757d 27 0xf34143305320a2f142c0a220620021d021a0218080f1e17012d02]⟩,⟨2,0x5190553cf067ccaf1a01a,0x10102101100,[.raw 2 0x3ddf75f 27 0xf3905380537053405330531052d052c0820021614150136020b04]⟩,⟨2,0x43f12bd00317edfc67f52,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0xa2f770705cdc61f39ea32,0x1010012000111,[.raw 2 0x1df7fd5 18 0x1390134012e012d012c02040c0131020b04]⟩,⟨2,0xe34f29fe9a592ef47bf46,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040136022204]⟩,⟨2,0x182460460df1247f2462a,0x1010010200111,[.raw 2 0x1df7fd5 20 0x1390134012e012d012c022202040e0131020b04]⟩,⟨2,0xa59a08440277c2b1945a,0x112111100,[.raw 2 0x3fd755f 18 0x1390131012e0204080134012d012c020b08]⟩,⟨2,0x4acd54d9ea1fa023ac0a,0x2011010001011,[.raw 2 0x3d77f75 14 0x12c0201390134012d020b02040a]⟩,⟨2,0x4e5e6a79df8a9ea81e1a4,0x1102111000,[.raw 2 0x3f5f57f 8 0x13102012e020c04]⟩,⟨2,0x1b5a96ec7cb1a950f76a2,0x1011010200110,[.raw 2 0x1d77fd7 21 0x5380a2d052c14230a220618020e020d0a11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11341.length) := [(0x3e7778a42b7dd2b735d84,3,39),(0x475be78a3c388bc81e468,3,40),(0x9a3cae39b3c5c5edd27b4,13,14),(0xf8caa303ff2920d71d232,13,44),(0x1d6d887495b34de867684c,13,52),(0x15eefe8171cd1a1a7ac9c,14,33),(0x330990debd7159f41f224,14,44),(0xb58980ad53bab69c2bdd4,15,15),(0x55decaff808e477b5a9f30,15,50),(0x162ff838fa24dacb32423c,16,33),(0x2397f30e6e86d43676f018,16,46),(0x7057990052898fa4ad1ac,17,17),(0x175537afdf55eb3af5428,17,29),(0x135cab81f3e11079dc6bb6,19,55),(0x4617517f7e0f3ae859f22a,20,57),(0x21417282141e8b192c178,22,26),(0x1fa57cca237c3a3bcf669e,22,46),(0x330e9b6dc75275ed60f5a,23,44),(0xa76511e9ff905b0e51688,23,56),(0x19aa438904091c7fd87598,24,24),(0x160e59a3cd761c33a31d1c,24,52),(0xf612979336c2ced0ec0f0,24,57),(0x689a62eaea51798e9b4bfc,25,44),(0x3246d7f112077344e3af18,25,52),(0x15948ca6a50168a86fd620,25,55),(0x370e22cf5fbcdfdfe04aa8,26,34),(0x2ab95ac1d97444bc58d53c,26,35),(0xa29234b79f4f6baf0b36c,26,44),(0x11d9d477214d8b9a5616a4,26,47),(0x4da5a34d06ae8654233016,26,52),(0x23557fbf63df86aefa2adc,26,55),(0xebda7e250a292088d21ae,28,48),(0x2ee17ead249dd22203d03e,29,45),(0x231bb9739986154dcb24f4,29,48),(0x50fb46fc9d2d64f3752a6c,29,49),(0x2f17061c1740e57dd451b6,29,52),(0x13d22a6073ffef740360b8,30,55),(0x16f58421ed9aa04d779cc8,31,44),(0x6e9aff2481e52ba9d562e,31,46),(0xb3b6e4df98c2a886db82,32,40),(0x2d6ff8caa0b9b2e04a3a46,32,48),(0x428fc3d6efa5d4f63de21c,33,35),(0x75e771a8bcee8c2caea700,33,44),(0x31c1bba77686442d73653a,33,52),(0x54e88dc39a7fe97f4bd054,33,53),(0x25366ca85fe72f16024066,33,55),(0x1ef8069f308af3d58d7b86,35,39),(0x7ee7db8c4e1613ee227d4,35,40),(0x6f417f5578d51f5422bf0,35,41),(0x2486f9909063c2c506c93,38,44),(0x13ee4618163a42f2ae224,38,49),(0x3898e771581f377ef3d89,38,56),(0xa21b6e8adae806baee640,38,57),(0x58623a4aeba45c819ed33,39,44),(0x1d78dd50cbd2ae828fc4c,39,45),(0x33140f41c14d4cf2a85b1,40,44),(0x1e9775161b3e3ce764c43,40,46),(0xbb10f646792d498e8a0e,40,51),(0x1c84c081afb675d66721a,40,54),(0x22d317383e7405aabcfe4,40,57),(0x653452393a8e88af09968,41,52),(0x1393300151dba94a4cebd,42,45),(0x8aaaa033b743d053298d,42,46),(0x8d2a28cc1aaa8242ac2bd,42,51),(0x48e16d760f2902d0610c2e,49,49)]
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
theorem conclusion : AffineWireTree.Solves t11341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11341

namespace W113Vega13.C00.N11342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xc40893b9362f7ef99e230,0x11021000011,[.raw 2 0x3d7dff5 23 0x133020f370532142f0a2e192d021a04180211020f1913]⟩,⟨2,0x86c889049298fd8097150,0x111021000011,[.raw 2 0x357dff5 25 0x133012f012d060f370532052e052d0220021a0418020e1411]⟩,⟨2,0x2a194371dc596410f0ba8,0x111201000011,[.raw 2 0x357dff5 23 0x1350209040f370532052e052d0220021a0418020e1411]⟩,⟨2,0xc481dd1cd464f7241cc74,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x17000c19cad67931fa42ce,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x1f8899948c9c7f4f5d926,0x111012000011,[.raw 2 0x3577ff5 31 0x133012f012d060f37143405320a2e192d052c0220021a041802111e031417]⟩,⟨2,0x8efc90c3dd01e7e95f1a8,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x453a795b54f12ad2da280,0x1001010111021,[.raw 2 0x1f7757d 27 0xa37053105300a2f0f2c0a23041d0a1a0419021014012d17012d02]⟩,⟨2,0x428af2568d6f58c09509a,0x1001210111001,[.raw 2 0x1f7757d 23 0x5370532052f052c0a22021d021b021804171413012d02]⟩,⟨2,0x3640d4064e7113462352e,0x110012000111,[.raw 2 0x35f7fd5 30 0x12e020187370187346e313c2d552c192b022714210a1d0a143611028e17]⟩,⟨2,0x112bc4b5f6bbb9dc04c90,0x110021000111,[.raw 2 0x35fdfd5 34 0x12e0205ee376434643301af3102c52f01e12c03291127642201be1d02de180bc317]⟩,⟨2,0x81f38e5d4149c8b529b2,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf370532052e052d0220021a0418020e14110133012f012d06]⟩,⟨2,0xc9da00eeb26266c921d4,0x111011000012,[.raw 2 0x3575ff7 10 0x133012f012d06013202]⟩,⟨2,0x3193ad098474dc9303d9a,0x1010012000111,[.raw 2 0x1df7fd5 29 0xf3714340532192e192d142c0220021a0418020e14150131012f012d06]⟩,⟨2,0xf0500df8df17dd691684,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x28acb53f19dd98a18e91a,0x2011010001011,[.raw 2 0x3d77f75 25 0x12c020f3719340532142f0a2e322d021a04180211020f1915]⟩,⟨2,0x60a976ff65bee7061d93e,0x1001010110021,[.raw 2 0x1f775fd 10 0x136022204012d020304]⟩,⟨2,0x2a170ede9c694dfe01e08,0x2111001000011,[.raw 2 0x357dff5 27 0x134012f022d012c080f370532052e052d0220021a0418020e1411]⟩,⟨2,0x3468e6ddd5ad0cb62fec2,0x2111010001011,[.raw 2 0x3577f75 27 0x12f012d012c060f3714340532052e192d0220021a0418020e1413]⟩,⟨2,0x3e2f7bc748bcff9c8bd70,0x1010012000011,[.raw 2 0x1df7ff5 20 0x1370134012e012d012c0a0131012f012d020208]⟩,⟨2,0x1869cd34f69574ba3c1c2,0x101102111100,[.raw 2 0x375f55f 20 0x131012f012d02020801370134012e012d012c0a]⟩,⟨2,0x50518230e8bf777fb6f4a,0x112111100,[.raw 2 0x3fd755f 29 0xa3705340a310f2e052d0220021f021a04180f130134012f022d012c08]⟩,⟨2,0x4474bf3af8ed663120464,0x11010200111,[.raw 2 0x3d77fd5 18 0x133022202020601370134012f022d02030a]⟩,⟨2,0x3f4ca55a5f69b05351106,0x1100100111102,[.raw 2 0x17df55f 10 0x132012f012d06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11342.length) := [(0x3b44cedcde6d20277e34,13,17),(0xb3c85a9f069386a02acec,13,33),(0x10e2e0564bd20942e7c1e,13,47),(0x1e7fe056b9cc84995eec4,14,14),(0x1f1a2dab28ca1804d6de1a,14,44),(0x356b8d867efd7911f353c,14,47),(0x26707eb98b4d450fc0710,15,15),(0x3835656fa749b2e0cda60,15,26),(0x87d08f3ed020ac7f3728c,15,33),(0x2e474a24af68207b1d673e,15,44),(0x2b99f2e6959bbad10c699c,15,50),(0x66dc593d3f00fc875099a,15,55),(0x73b8daebadda711b8bd00,16,47),(0x7cd822ee5f5b22ef3c33c,17,17),(0x948dfb60971623a75865a,17,44),(0xa90268ce34d034cf2491e,17,52),(0x738578e42847517829828,19,29),(0x569c59b6b1f754520e5bc,19,45),(0xaa539330f685e30d18cfc,19,47),(0x15d67eed8afcd2644dc2e2,19,52),(0x5d52b7c3cac7d7a1af69a,20,52),(0x2efb89a13515a45586a3a,21,44),(0x3ad1ac30b85ca310832a,21,52),(0x1dd019f0992f4fd7809d54,22,46),(0x2ed71c510ebddfab92e440,22,55),(0x3acaa16bd25b1a0bfc804,23,44),(0x689a3679074540dbafee,23,45),(0x130c8a90a6a46dbaf7b078,24,24),(0x1a9dca70856b7d22ba006,24,42),(0x704b5945d9439493dc160,25,29),(0x58ca3d5a5b1d2ab30f5328,25,44),(0xa8f45cdf2da2ef108437e,25,45),(0x2965a89f43d2edc796bc8c,25,52),(0x58f1c130a899e9cba13770,26,35),(0xe4e626feaa2bf55807994,26,45),(0x3de6a14da341412544e5e,28,46),(0xfbc17daeecfed6c1b7ea8,28,55),(0x9b528d3f26151fb608266,29,48),(0x1390d2195d93c25fccfdd8,29,52),(0x2a75d6c71e7a193e69fbbc,30,35),(0x66ec389aaf419e1812ade,31,44),(0x360ca4e0c3a3931d1c90,31,53),(0x11c4e6b61bfc6dd10d350,32,32),(0x31d836d773f2f36434334,32,33),(0x3ab0ef85c900c55c88d78,33,33),(0x89c9b41dd6ebdfadc63c28,33,35),(0x2919ecd8ddc63e51bd6dac,33,44),(0x655aa51ca344528e680552,33,53),(0xa7d00f65992620eeab08,34,38),(0x4c7a2f893b9f972c44f4c,34,41),(0x6ebe9480d5750a88fd56c,35,38),(0x214989debf524ab3d360c,35,39),(0x95a0e432b13eec88ab67a,35,41),(0x2f913d3d096c8b4d2920,38,44),(0x55a0d8414d286edec406,38,51),(0x62190e430f46cac017888,38,55),(0x2659d06ab1b88f59c8467,39,45),(0x16496b68dec0d4c4ba3a3,39,46),(0x3faa7b83644268c19dc5,40,46),(0x3eff9618a199c31fd5db2,40,51),(0x35366e0bc463199ea6cb,40,55),(0x2ff4b1c201ab2cebf4f0c,41,45),(0x17c7d378272869be702bd,41,47),(0x5639517f947db475fc111,42,46),(0x199bd378992e38056f434,42,51),(0x4b87014f8de685345915e,44,50),(0x19bf8820823a25d9e1fa4a,47,47),(0x1f2f1a338e199c965fdd9c,49,49)]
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
theorem conclusion : AffineWireTree.Solves t11342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11342

namespace W113Vega13.C00.N11343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x19374fa9dc719051ec62,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x2a35f8928855d25adc8c,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x1e17e62a18425b4555be,0x21011000011,[.raw 2 0x3f75ff5 10 0x133020136020c020406]⟩,⟨2,0x528252988f17763cba4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0xc5f1366b38862a3e746,0x1001010111102,[.raw 2 0x1f7755f 21 0x5360a34052f0a2e052c0221021a06180f11013502]⟩,⟨2,0x1c97ffd1fa0227b25d14,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,0x9b7c1ba8f10b49e831a,0x1001010111201,[.raw 2 0x1f7757d 21 0x5360a34052f0a2e052c0221021a06180f11012d02]⟩,⟨2,0x6bcac4f42b9d5a88262,0x10101000112,[.raw 2 0x3dddfd7 10 0x1330132012d06012f02]⟩,⟨2,0xd024b0fb1994e644d5a,0x120110101100,[.raw 2 0x37d775f 14 0x1360207040134012d012c020408]⟩,⟨2,0xca574553e1d06626c36,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x4f57ba5f5538d61997c,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x9a6b661ce3cc3063466,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x86ffb8aa167859eb312,0x1021001000011,[.raw 2 0x1f7dff5 14 0x134012d012c0601360207020406]⟩,⟨2,0x3700f61568b774a8746,0x1102111000,[.raw 2 0x3f5f57f 8 0x13102012e020c04]⟩,⟨2,0x1d29beca0a0ad4242f8,0x1001012110001,[.raw 2 0x1f775fd 10 0x134020704012d020304]⟩,⟨2,0xd79944031805b89496,0x111011000012,[.raw 2 0x3575ff7 10 0x133012f012d06013202]⟩,⟨2,0x1e46efc3956c67576c7e,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x67b63d3f468d909b5a6,0x120100101100,[.raw 2 0x37df75f 8 0x13602012b020404]⟩,⟨2,0x6fd3191adb968593922,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013602]⟩,⟨2,0x4d3fb3a23c52df3a42,0x1021010001011,[.raw 2 0x1f77f75 23 0x12c0205360534052e052d0220021d02190218020f0a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11343.length) := [(0x14545c7f28c4aae9e57c,3,16),(0xa78bfd101963a33128e0,3,26),(0x1c04d2470536ae38a56c,3,33),(0x77e02233c4a1ef6286cc,11,33),(0x9696b14bebe8b0c3ba2c,12,33),(0x10975d08d0ecd0079540,13,17),(0x7bd8fbc5e57c4bed418,13,33),(0x1f49257948a1fcf412f6,13,44),(0x178852f486f94b61910,13,54),(0x2182b3b0265a2a49ced0,14,24),(0x42362678b92efe5350cc,14,44),(0x1ff0d338f59e7584f226,14,45),(0x1fd4688925b27bd74946,14,47),(0x55f782a0668900253720,14,53),(0x288bad59cb8bb0778e0,15,15),(0x13ea6c4b9649fabcb0d4,15,32),(0x2cef347b86f9ff92d492,15,50),(0x2f4893c1fa754b65a8a0,15,54),(0x15cc11933379ee5685e8,16,35),(0x110e4dce6e50a6fa7332,16,44),(0x44ef40f98e958c78c98a,16,46),(0x918cf1a55d0421c8438e,17,45),(0x2397b945267c0ad8bc90,17,47),(0x3410fd70969eb748b882,18,44),(0x16481f19f8f398cef4b6,18,47),(0x5cedaee88d0ec5ef8c4,19,44),(0x562ebe76d057b34e6fa2,19,52),(0x13221297dd01f3d12b42,22,45),(0xf272f4f2b8c0759a13c,24,24),(0x40b858454e0c41210ca,24,38),(0x4c94c7b83a2f7b0529c,24,40),(0x2eaa858fc5a613e1c6a,24,42),(0x1ca4fe915a8851276c1e,24,54),(0x2d5d33e61f38b6a1318e,25,44),(0x525f318bbe80739ba4e4,26,35),(0x108adb999532720312,26,39),(0x4ccf4fa75088e2f8b96a,26,46),(0xadc6b3af7c68b8780ee,26,47),(0x11a51dc0ae7aadeafdba,27,46),(0x524ba7561e1dc3b5e42,27,47),(0x3372b74b4f91ed69755e,27,51),(0x672e8929a36d5e3e104,28,47),(0x67f186fd8131aa73cc48,29,46),(0xa319bff4cb8c1045540,29,47),(0xc9b2a75986fd34b6da6,29,48),(0x2cabc4cd78044e10a0d8,30,35),(0x24167bb51ae4e322998c,30,54),(0x31db642370cd929d4652,31,52),(0x7e5ef9efaa485f6d4b1a,31,54),(0xec2964d704e0d292860,32,32),(0x14120e37b5c94ec01438,32,33),(0x1b3c74f9b36a5666aae6,32,48),(0x7bfd7a1768040da5e40,33,33),(0x56fb4927df17a938231e,33,44),(0x18d075f2560ade32b320,33,45),(0x338fe9903a461fffbfa4,33,53),(0x52a32d52e11dda76bca,35,39),(0xb61c5e9ae47e2323d50,38,44),(0x54a26cae7e23418e2e3,38,47),(0x215de698963c1bbfaf9,38,53),(0x11b9359226fe1cc9daa,38,54),(0x2bdf6989edcb236867,39,44),(0x33ada7427150ab85f9c,39,45),(0x13e7a5b54aa8847cd08,39,52),(0x14eadcb6c978be0914e,40,44),(0xdaa2fbe86144662b246,40,53),(0x690ca6df1163276017,41,51),(0x4a80b62b9f900dcc661,41,52),(0x29bc5c22e4b1e4ed6fe,42,46),(0x1f4e13b18b976c516,42,51),(0x775f5fe6035d137d4377,49,49),(0x7d0b540ac2c62adaafa8,49,52)]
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
theorem conclusion : AffineWireTree.Solves t11343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11343

namespace W113Vega13.C00.N11349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,14858,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201350131012f06]⟩,⟨2,0x393ad,0x11021000011,[.raw 2 0x3d7dff5 8 0x137020136020404]⟩,⟨2,0x5fcf3,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d0205340530052f052c0a240a22021d041804171413]⟩,⟨2,0x26cba,0x1012010000111,[.raw 2 0x1df7fd5 10 0x134020131012f012d06]⟩,⟨2,25623,0x1001210111001,[.raw 2 0x1f7757d 23 0x5340530052f052c0a240a22021d041804171413012d02]⟩,⟨2,0x2a6c6,0x1100120111100,[.raw 2 0x17df55f 8 0x136020404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11349.length) := [(24595,0,0),(48884,0,1),(49774,0,2),(49051,0,3),(48989,0,4),(50229,0,5),(49533,0,6),(49637,0,7),(49014,0,8),(48612,0,9),(49971,0,10),(48743,0,11),(48870,0,12),(0x1d292d,0,36),(25061,1,1),(49078,1,2),(49871,1,3),(48961,1,4),(48961,1,5),(49813,1,6),(48593,1,7),(49382,1,8),(50320,1,9),(48453,1,10),(50175,1,11),(49636,1,12),(24385,2,2),(49451,2,3),(49233,2,4),(48772,2,5),(49497,2,6),(49477,2,7),(49808,2,8),(50085,2,9),(49079,2,10),(49625,2,11),(49580,2,12),(0x1e03e2,2,34),(0xc4fff,2,44),(24804,3,3),(49386,3,4),(49377,3,5),(49428,3,6),(49008,3,7),(49226,3,8),(49523,3,9),(49076,3,10),(49662,3,11),(49485,3,12),(23972,4,4),(49926,4,5),(50240,4,6),(49216,4,7),(49079,4,8),(49817,4,9),(49008,4,10),(49150,4,11),(48877,4,12),(0x46bf6,4,35),(0xf16b0,4,45),(0x7de5b,4,51),(0xd6f4b,4,54),(24270,5,5),(49018,5,6),(49858,5,7),(49984,5,8),(49902,5,9),(49321,5,10),(49501,5,11),(49804,5,12),(24434,6,6),(49367,6,7),(49502,6,8),(49165,6,9),(49491,6,10),(49566,6,11),(49699,6,12),(0x16f272,6,44),(24963,7,7),(49316,7,8),(48841,7,9),(49988,7,10),(48745,7,11),(49043,7,12),(24506,8,8),(48842,8,9),(49632,8,10),(49063,8,11),(49012,8,12),(24339,9,9),(49482,9,10),(49540,9,11),(49381,9,12),(24804,10,10),(48908,10,11),(49179,10,12),(24864,11,11),(49394,11,12),(0x142561,11,33),(0x81337,11,51),(24588,12,12),(0x32de4,12,33),(0x1a129a,12,51),(0x243c2,13,48),(0x2ac92,15,52),(56828,17,29),(0x78f33,17,34),(62360,18,25),(0x32ba7,18,36),(61723,18,55),(29101,23,44),(13529,24,44),(0x80a3e,24,47),(99478,24,52),(0xe0659,25,35),(0x1b9ad,25,44),(10953,25,50),(0x1c3b2,26,32),(0x29251,26,35),(7705,26,40),(0x25bec,26,44),(0x11e114,26,45),(0x42f48,26,52),(0x83bfb,29,48),(51154,29,49),(0x48a7c,29,51),(0x805dd,29,53),(0xd5629,32,34),(0x1f992b,32,36),(0x722c0,32,44),(96111,32,51),(58032,32,52),(27509,33,33),(0xe4c41,33,34),(0x6e483,33,35),(0x4d793,33,47),(0x22418,34,35),(0xdf0a0,34,47),(0x136999,34,51),(0x75a34,34,52),(0x1288a6,34,54),(0x1a3eed,35,35),(0x17a374,35,36),(0xa68fb,35,44),(0xb88a2,35,51),(0xb5899,35,52),(0x18cc7e,35,53),(0x25ad6e,35,55),(0x36f61b,36,52),(0xf0667,36,54),(34060,40,48),(0x2044b1,44,46),(0x3db08,44,49),(0xf28d1,44,53),(0x7b518,44,55),(0x413b2,45,45),(3734,45,49),(0x328137,45,51),(0x41dbb,45,53),(0xe317f,47,47),(0x489ed,48,48),(0x124491,48,49),(0x70395,48,50),(0x9cffb,48,51),(0x11909e,48,53),(0x31e1d,48,55),(0xa3a9b,49,51),(0x8ee2d,49,53),(0x76bd5,52,52),(0x48d70,53,53),(0x3d66d,53,55),(0x90fef,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1054,![23,-40,-3,-18,-1,8,-4,30,7,-18,27,-26,-11]),(1460,![0,18,15,-1,40,-2,-24,0,-1,-26,16,3,9]),(78272,![0,1,-2,2,1,-2,4,0,-3,-1,2,-3,2]),(170,![32,-9,-26,4,22,-40,-13,13,26,29,-10,12,21])]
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
theorem conclusion : AffineWireTree.Solves t11349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11349

namespace W113Vega13.C00.N11350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x274dc5c69ffe95ac770,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201370134013106]⟩,⟨2,0x1798c70b46bee40826b4,0x112011000011,[.raw 2 0x35f5ff5 14 0x134013201300601370134013106]⟩,⟨2,0x27700aee9e24c0c61de,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340132013006013702]⟩,⟨2,0x15435b71a36f1807c356,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d0205340530052f052c0a240a22021d041804171413]⟩,⟨2,0x634a20554ae93ced6c8c,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020a370a3205310a30142c0a240a22021d0a1a0619020f2317]⟩,⟨2,0x20107f4bda4376dead8e,0x1001010111021,[.raw 2 0x1f7757d 27 0xa370a3205310a30142c0a240a22021d0a1a0619020f2317012d02]⟩,⟨2,0x524408bc7a6318743a2,0x1002100111100,[.raw 2 0x1fdf55f 14 0x137013401310601340132013006]⟩,⟨2,0x12ade384fa55782a3aba,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x13068c6ded45738d9108,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370201340132013006]⟩,⟨2,0xfef6cf1a7e656040316,0x1001210111001,[.raw 2 0x1f7757d 23 0x5340530052f052c0a240a22021d041804171413012d02]⟩,⟨2,0x1bdedc846439616be70,0x100102111100,[.raw 2 0x37df55f 10 0x1370131012e06012b02]⟩,⟨2,0x11df117ae0af5782ebd2,0x1110010002110,[.raw 2 0x15f7fd7 14 0x1370133012c0601340131013006]⟩,⟨2,0xe56c2a9f9c4e8ba2c6c,0x1110010002111,[.raw 2 0x15f7fd5 10 0x137012e012c06013102]⟩,⟨2,0xc0f19dcfd58ce457f1e,0x1112010000111,[.raw 2 0x15f7fd5 10 0x134012f012d06013102]⟩,⟨2,0xf06669686fa16ef7f6,0x1200100111101,[.raw 2 0x1fdf55d 10 0x1370134013006013202]⟩,⟨2,0x1ec4dbb8866b06bb5db6,0x11011002011,[.raw 2 0x3d75ff5 10 0x131012e012c06013702]⟩,⟨2,0x1716ffd8bc6f23579074,0x1012010000111,[.raw 2 0x1df7fd5 15 0x1340201370132013101300209020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11350.length) := [(0x1d5069d727ef2c6abaa0,0,40),(0xf7a5367fa78b76556b6,0,41),(0x2001d29b304d2021d694,4,13),(0xccd2ad4426da8a830a0,4,33),(0x1976e828f88b15f7c86c,13,25),(0x272c7efcee2dfb0a9a8,13,26),(0x9f1637c1e9cf9f6da18,13,33),(0x1467308eb927a2b7afee0,13,35),(0x8d03c644778052430d06,13,44),(0x3affbf4fbeeb4c1d6236,13,55),(0x60d868d7b1b77ac1444c,14,34),(0x480c3ca3471d56f16460,14,36),(0xc5da82c9af25f078016,14,44),(0x1c6dcf0e1de43362ffc4,15,32),(0xe556e4fb4baa41dbc50,15,33),(0x2e4c068472d66f507680,15,46),(0x3f114e8e6730e79d8ed6,15,52),(0x18f5402216dc053fac60,16,51),(0x2486c7369668a2f70e88,17,29),(0x48d5084574dff574a094,17,49),(0xf5343fee59dfd9a399c,17,50),(0x25e4718fd18799a8148,18,25),(0x8dcd360aaf1eebbce12,18,53),(0xfc30ba135dbd4b84ba,20,48),(0x16be935a04689386e9cc,20,51),(0x54c7b7249b91c9a073d4,21,36),(0x4aeb695663ff4e486d0c,22,36),(0x641542b1d785c18548dc,22,44),(0x2dfdae04514a38390bf0,22,51),(0x155a2f2195ba46e824e8,24,24),(0x11a4e98db409099bb278,24,29),(0x9a96166ad128cf2edfd0,24,34),(0x1db4b784e129564b78c,24,40),(0x9e4eb3ebff26b317a1ea,24,52),(0x143e4c8591e4d0623738,25,25),(0x3ffdd49fec992c444430,25,32),(0x7222cda2ffc81e0a25bc,25,35),(0xc3099932ef7702285594,25,44),(0x2cba026b08c469dab666,25,49),(0x18a9789c8a72fb23bb60,25,53),(0x1ee84498f9a0ce1504a80,26,35),(0xb4bf7a50dee0e7831ecc,26,44),(0x5b5b52e55092d8e07da6,26,55),(0xb6dbc4c47905506934b8,27,34),(0xb83a74e9d3e10bc574f4,27,52),(0x84b2ba1de036d86bc14c,28,51),(0x2a47464e3ee14dfb4624,29,29),(0x10e3d35f1c7173b9b2458,29,46),(0x4333eb8a1484933151d2,29,48),(0x369e83b623353312448c,31,36),(0xf51b90c3cd0287f0d34,32,32),(0x21cc1ce453c5467a4e368,32,34),(0x11996df36327e903a2d18,32,36),(0x1049b7e54b4a623eed724,32,44),(0x575c731382d6ea2db8aa,33,44),(0x3c78f50e7ad21723e016,33,51),(0x527fc16ce651a51ced4,33,55),(0x20dac40d46d9918a240,35,39),(0x9ed4a1e9ac80ffa65dc,36,38),(0x3111b6feb470223ce44,36,40),(0xd047692b9ad920571bd,38,48),(0x1fbcfdaea39ca097c0b,38,49),(0xd077f448b60f1eb45af,39,51),(0xa6a71ca1c83c608b571,40,44),(0x349d67e55dd5dab8fd7,40,48),(0x12c7929ec6784258a98d,40,49),(0x2d913236b90e7e3721b,41,49),(0x70fbe6994940122d37a,41,52),(0xc71d12574ff7dbd13d4d,44,46),(0x68298068394fbcc67e14,45,45),(0x565219b744c48743ee96,49,49),(0x67e5807b25cbc8acdf48,49,50),(0x560070a47604c8593db5,49,53),(0x2ef2e2bec2cd44ef79db,53,53),(0xf9939adaeac51d2c0abc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t11350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11350

namespace W113Vega13.C00.N11353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1cd3ef48f527e462da,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201350131012f06]⟩,⟨2,0x928b8d20e497b324c,0x1110012000111,[.raw 2 0x15f7fd5 10 0x135012f012e06013102]⟩,⟨2,0x24981a865d7338ea6e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x134020131020b04]⟩,⟨2,0x1bdc8f7d227a807a2a,0x110010002111,[.raw 2 0x35f7fd5 10 0x1380201350131012f06]⟩,⟨2,0xebcffd6af02ed6826,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1380135012f06013102]⟩,⟨2,0xda1f3ea02d5d727ee,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d0219370530142f192c01285a242822081d081a021914180e170a126e1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11353.length) := [(0x6e35fbdfe01f057722,0,44),(0xb5061d3fdfd1715998,2,13),(0x1226026a9e9288b5b4,4,29),(0x2af61d0562d2f6952c,13,26),(0x47c31d86d8ba991c8,13,33),(0x11ed8832723e9041dc,13,45),(0x997ccde1af977602c,13,46),(0x3358051f834f815150,13,48),(0x5ec8cedbd2fc8038e6,13,53),(0xd9c138f712be32658,13,55),(0x14e037af3f523595f4,14,34),(0x41efd55c55d9421480,14,51),(0x2283752302e2e2664c,15,24),(0x78c4defc62cc2b26c,15,25),(0x4839f43e5941640fd8,15,35),(0x5ccd7f5b12c7a5e694,15,36),(0xf3760cee636c1360c,15,48),(0x916475d953a938874e,15,55),(0x4a52a8f084a617ff46,15,56),(0x19fda6c2378ecab1e2,16,56),(0x104c0061c21a9abbbe,17,53),(0x10af2ad1bd1b2aa08c,18,34),(0x37ccc5f6bb0b859e86,18,44),(0x72b8a7136f50195be,18,47),(0x36a8b64fd867bf717c,18,50),(0x750c00e0a68df6787c,19,47),(0x43aa180589e0b6ad3a,19,53),(0x9b1e06cc40679d394,20,24),(0x7aabb7199e134a461c,21,34),(0x7063239b9fa6715a60,21,36),(0xcc2f533abfd9f25b2,21,44),(0x70d4a5aaf7bb20f096,21,51),(0x51f5e944594253e0c,22,24),(0x83e77ca52ffe66d648,23,36),(0x3b3701856cc0f3ddb2,23,44),(0x27d352b352ec77cb7c,23,54),(0x37bfc51ec79d06798,24,24),(0xa33814f066f062414,24,25),(0x5052e8b814efb71fc,24,32),(0x17281b3c52b5eefb0,24,38),(0x16b88a077ea7b442a,24,44),(0x63a6172a2db2e7b140,24,53),(0xea4372474ac3515b8,24,54),(0x17138dfc0de00f9518,25,36),(0x6612e605e09c74fd92,25,55),(0x8853267474e7db27c,26,29),(0x4b5fae4f8e39d674f8,26,34),(0x4bcd6629378bcf2da6,26,51),(0x4dd08dfa8821d3487a,26,53),(0x825f9af866f236d4ee,26,56),(0x1a4f6f5d2862e8088,27,54),(0x75a643cb4ecb48e758,29,45),(0x7f7660e2f4ef03b5f6,29,56),(0x295ca0d6215c050238,32,44),(0x2fc98c8e3702c4fc3c,32,51),(0x1a9e2bea4f08435d2,32,54),(0x14428a4ece77b790470,33,34),(0x5b3a27e737662b0bc8,33,51),(0x5d63af75066a8eea8,33,56),(0x10176504a71c556b2c,34,42),(0x788c6a579668b2ddc2,35,50),(0x11175d00a369fba86e,36,40),(0x373486e90e532800c,36,41),(0x73a8e4ff0bf522e2,36,42),(0x2cd59e9e7130eef7092,36,46),(0x300a4e79e45351f2ae,36,52),(0x5d77da0ebe98cdfb8,38,51),(0x17e7d222431c37c61,38,54),(0x1352b309a96858d3,40,40),(0x332d24cdbc9fa564b,40,44),(0x1b7ba438205a736ce,40,47),(0xb0d76beb332203e4c,40,54),(0x684c01611bc28377d,41,54),(0x1d21eadb1248754e1,42,47),(0x11a796fe388252062fb,44,46),(0x472b6d8f84a832b49a,44,52),(0xa7e7de985607dfc6db,44,55),(0xd86ba9d0069a579743,45,53),(0x519fe2f661fa34322c,48,50),(0x17c213d8a77f36ff9b,48,54),(0x6cc9e66b0735821dfa,50,55),(0x8f49d79f0c7b544679,51,55),(0x4037780dc94aa37e22,53,53),(0x11a148e372ac79e3ed2,53,56),(0xb8d985cfcd74680950,55,55),(0x44078c24d7d9763bdc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11353

namespace W113Vega13.C00.N11355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6793f60dbbfb3fd19dc2a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x6f1fd1df61d6da1a45750,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013802]⟩,⟨2,0x13b6cc68dfd2cd5915675a,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x44ae231ae3cf7c6844688,0x1112010000111,[.raw 2 0x15f7fd5 8 0x134020b04013102]⟩,⟨2,0xde7b03589eea5fd4cbdd6,0x12010000111,[.raw 2 0x3df7fd5 10 0x137020131020c020b06]⟩,⟨2,0x2c807eea266ec7e4a8e56,0x1012010000111,[.raw 2 0x1df7fd5 8 0x134020131020b04]⟩,⟨2,0x178dce44c07c9d8a44332,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x4c395904d8b71320f514e,0x1021010111100,[.raw 2 0x1f7755f 29 0x143614340533052f142c012628230a20041a0c18060f0a0c3719013902]⟩,⟨2,0x4d88991fdce633d68956,0x11010200110,[.raw 2 0x3d77fd7 29 0xa381e370536193305320a31052d1e2332220418061432170130020c04]⟩,⟨2,0xf0a7895611a4621a4e3e0,0x120101000011,[.raw 2 0x37ddff5 29 0x13902143614340533052f142c012628230a20041a0c18060f0a0c3719]⟩,⟨2,0x49e08fb50e772095aa474,0x1011012000010,[.raw 2 0x1d77ff7 12 0x1380133012c060130020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11355.length) := [(0xfae2ea946da9552751914,13,47),(0x2d0cadd88049cfe4fa3d2,13,54),(0x2014a38d6e8c1ea01204fc,14,34),(0x1083fa654aa939c97384a4,14,44),(0x564237777a6de6d90a2b8,14,51),(0x14751316dbd308747487c,14,53),(0xf14fddac036b96865648,15,15),(0x645a48cd719477de0cc5c,15,22),(0x97a5916fc85f44e8533d4,15,26),(0x6c6a402fc58837702f710,15,32),(0x595f1d8257354cec974b4,15,33),(0x108b7eec60ff228cf8c12,15,44),(0x138661ed2010873b365750,15,46),(0x26a7d372a5dabf4abd350,15,51),(0x229c12d09ee828092774c8,15,52),(0x1fd1b35999a7de38f9eab0,15,55),(0x3665bf59bb146083b65f4,16,53),(0x101b215704cb26e2e0b3b2,17,47),(0x61ba8486c0174092302c4,17,56),(0x1e7dd29bbc09537facfc4,18,29),(0x98f3279ae26d1d6a9fb16,18,47),(0xc41f340354ca7de66a3b2,18,50),(0xb2cefde6a2c9595db61f0,18,56),(0x213e5026bd4e13506bd466,19,47),(0x156f6ac55bc96deb642b38,19,53),(0x26dbc9be9ec92e6b3f020,19,54),(0x2b3c4dcc687a3efafd28,21,34),(0xc06d16b2061b0b2bd6788,21,44),(0x2d3a3f7b3e978c18c0f066,21,51),(0x64ee845235f7c85a22fb8,21,54),(0x15693f5b528a0ddfe38e78,21,57),(0x3d667c48d51dc82148ca2,22,51),(0x177a9c721fef1872af0eb2,23,44),(0x373bad20364e93a7a65aa,24,38),(0xd9e1d64d6ae27923b2c8,24,40),(0xbf786666a3cd7bbf737ba,24,44),(0x1b3ca6a47f99590fe55dca,24,51),(0xfd3f37ed62e63da1ad87e,24,53),(0x33417f6d7d6c7acbacb20,25,54),(0xd874cfb35204f6a42a11c,25,55),(0x6f8b12e3542b8b6a87f1c0,26,35),(0xe7a01874e2f5c207d2d2c,26,44),(0x12660dd23f44feffc79b44,26,51),(0xc705d540af159f1a5eb94,26,53),(0xd731b76284496a253232c,26,54),(0x53decd1cb874d823e302c,28,54),(0x7e8f4bb16afaeb06cb680,29,47),(0x6bbdeb7586891d9e925a8,29,53),(0x1b2c759b26cee3e471b978,31,35),(0x12eb7b4d6d17c2802ccc0,31,44),(0x1f1404baa367b97a27b600,32,34),(0x1c824ee8fcf2f043206b2,32,48),(0x67da1d8a336e1d578fb24,33,33),(0x3fdf5c44f79a032195e52c,33,35),(0x18392bd0d9d99c275703ea,33,44),(0x10cbb065ca303b40c37e14,33,47),(0x5d9254937938dfb941f2ee,33,51),(0x9f33e8ccc9d038bed934a,33,54),(0x26d55b22b5abdfc970d9f4,33,57),(0x1f3f749f9f8ba09b2268a,34,40),(0x63c86dbb5907419e28498,35,40),(0x3a5774141622771fac862,35,41),(0x3d9873d281949a6c85bf4,35,42),(0x628d847afe222ce955ab6,36,38),(0x9508cb10ecbed6f2a3a90,36,40),(0x173000d436ccb159de2c2,38,44),(0x54e321e50fe39f81fe09e,38,51),(0x2f1df7c730fb1b19de6c2,39,47),(0x481031a710f699c1e77,40,40),(0x20aee2bbe03074c726803,40,44),(0x2961490524c18480a5212,40,48),(0x1a084f6b1978cd04bb9eb,40,54),(0x1ec05f615b403179ed630,40,55),(0x133a6203169d0c1aeb569,41,54),(0x528470d82f9e27623473e,42,51),(0x10214327f9e807116fb80,42,54),(0x16e290fee76144fc86584,42,57),(0x5458e27be0dad7164c0b44,44,46),(0xa079d7fbcb4909001d8d8,52,53),(0x44e3040e680646e840164a,55,55),(0x20b248f4df9ad62a139e9a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11355

namespace W113Vega13.C00.N11356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x85ba5de88667b07ed98,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x6ca42c213dbdd62f6e8,0x11021000011,[.raw 2 0x3d7dff5 18 0x138013701330130012c0a01390224020b06]⟩,⟨2,0x1071bcc6e50a9eaaf6,0x111021000011,[.raw 2 0x357dff5 29 0x143723320a30052f142e052c0a2b0a240a22021d081237170139022404]⟩,⟨2,0x280560edc58cf718a5a,0x11012000011,[.raw 2 0x3d77ff5 20 0x138013701330130012c0a01390130012d020c08]⟩,⟨2,0x18aa07e0c0d5734f714,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013802]⟩,⟨2,0xa4f998d7197cfdc2c08,0x1012010000111,[.raw 2 0x1df7fd5 8 0x134020131020b04]⟩,⟨2,0x3130cd394345d1ccb2e,0x1001210111001,[.raw 2 0x1f7757d 31 0x19370530142f192c01285a242822081d081a021914180e170a126e1b012d02]⟩,⟨2,0xa3497c7f817d6639358,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201390134013006]⟩,⟨2,0x21b788751d2a9cdacd4,0x110101000211,[.raw 2 0x35ddff5 10 0x1340130012d06013902]⟩,⟨2,0x1adbd452f6e98eccf7a,0x1001010111201,[.raw 2 0x1f7757d 10 0x1390134013006012d02]⟩,⟨2,0x15d4c1621cef8d56b18,0x1001012111001,[.raw 2 0x1f7757d 10 0x1390130012b06012d02]⟩,⟨2,0x2381811fb2e676f6ba0,0x111001020011,[.raw 2 0x357dff5 10 0x136020b040139022404]⟩,⟨2,0x1c25eabfb45c46f0228,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201390130012b06]⟩,⟨2,0x963107e10a5ea702d8,0x12010000111,[.raw 2 0x3df7fd5 10 0x137020131020c020b06]⟩,⟨2,0x3f040b51932848f2840,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390130012d06]⟩,⟨2,0xa89a69b663c6dcc592,0x110210001111,[.raw 2 0x35f7f55 12 0x1370224020b020308013802]⟩,⟨2,0x3b5e3dc8ec9d0114b10,0x1001010121100,[.raw 2 0x1f7775f 10 0x1390201360224020b06]⟩,⟨2,0x1e0fe5b8da958aa92e8,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390201340130012d06]⟩,⟨2,0x12baf1a1ff7e02595c0,0x1010010201110,[.raw 2 0x1df7f57 27 0x13901350133012c02240223022202030211013801370130020b08]⟩,⟨2,0x4eabf5f205cf8337168,0x1110210001110,[.raw 2 0x15f7f57 18 0x139012d012c0224020b0a01380137013006]⟩,⟨2,0x82bf9e85736568b63f0,0x1000120111100,[.raw 2 0x1fdf55f 29 0x139022404143723320a30052f142e052c0a2b0a240a22021d08123717]⟩,⟨2,0x5ad42be3d2e81c649dc,0x110101020011,[.raw 2 0x35ddff5 10 0x1360224020b06013902]⟩,⟨2,0x2ecb95de7fa1f8466e,0x101101210001,[.raw 2 0x375ddfd 27 0x13801370130020b08013901350133012c02240223022202030211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11356.length) := [(0x5695a46d9081f4a3ee90,12,26),(0x29d41f40ddcad8009a2c,12,33),(0xcac9475f48218074854,13,44),(0x6881892b1834e74dd82,14,44),(0xb3bf7bb9f5c6a12f11e,14,47),(0xb4fe966158ba33795e4,14,51),(0x3405a60ce0fd5b8c20c,15,33),(0xc1c27f89a0b6a76f680,15,36),(0x556e321554a731acf52,15,47),(0x11f683ee047ec2011bf6,15,52),(0xa3fadb570d93e019c00,15,55),(0x7d87498db9281a51784,16,47),(0x4fcd9c6c85fe4afbd70,16,53),(0x7dbfd4b3147641fa91a,17,45),(0xe01199872885c82fc00,18,18),(0x8e2475a3dabde1b7f4,18,19),(0x250c45866cca2073b974,18,50),(0x138684d5b457d8672978,18,56),(0x7b24869af394bbbae14,19,45),(0x193b3b1982bf02747ff6,19,47),(0x1e318975504cc7e625e6,19,53),(0xc2b2fb4cba383a79e9c,21,36),(0x177621ba5bb11cdb355c,21,44),(0x1e3500962c1da28f3a2e,21,51),(0x12a5cc9362ca31bc8da8,22,35),(0x2e65cb8ff2ad631d70d4,22,36),(0x12445697fab40508550e,22,51),(0x54de23af18eb77258ac,24,24),(0xd2c107041045d997cb0,24,55),(0x1b43980a978b54329060,25,44),(0x1af63f7ef09779f7c4e0,25,45),(0x6c7c6fc6e0d0a626012,25,54),(0xa49ad9309b9706f3f66,25,55),(0x32fb5d480d3b04ae8c18,26,34),(0x9057bef3dddd3046ff6,26,44),(0x2b9c9e702d8e7254632a,26,47),(0x189ffd0c265927c9fdde,28,48),(0x2f5a4e9f9a993edf284,29,48),(0x43d4f5a26341a0cb7b4,29,51),(0x52111807ea3ae5d2cc0,31,35),(0x1656d57020f0beeadf8a,31,44),(0x11c0995cb9349fa6edc,31,51),(0x892545683a03a55c9cc,33,33),(0x64aa74e81b404492b90c,33,34),(0x1eb08bfbc1818d987584,33,35),(0x23f1a98cdf3730d13214,33,36),(0x1ca96b8e94c8fb9ba226,33,44),(0x3ca4c2079285f1a5a776,33,51),(0x159ef9e9a37ef5963de0,33,53),(0x4d41d8949e6fe158d00,34,38),(0x2466c5ffc14db3d2,34,42),(0x443b59802fb0f753052,35,39),(0x8a0ac8a20a9e5e3538,35,40),(0x9dcfc79a938bad1400e,35,41),(0x6df70c7deb30a1e2c62,36,38),(0xb1e25533e1e504fb6f8,36,40),(0x16944d202af154ee98e,36,42),(0x18dfee70c2047bdbf19,38,44),(0x37e7cfa3b9ee642546e,39,51),(0x2c07d64c76b8a04ca8b,40,44),(0x2a62a2e1ec13e076bca,40,55),(0x12b2488727b16b3bc3f,41,48),(0x4132f8bd8309f37c09a,42,55),(0x2b95aa64f2add85b42f0,48,54),(0x11dd7c8d09533d12772,53,53),(0x21ffcd57118cea6df825,54,54),(0x185c92e317091a7be245,55,55),(0xc50f1027dc0eef79711,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11356

namespace W113Vega13.C00.N11358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,41698,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d0205340530052f052c0a240a22021d041804171413]⟩,⟨2,0x54f4e,0x11012000011,[.raw 2 0x3d77ff5 8 0x138020137020204]⟩,⟨2,0x58922,0x110101000120,[.raw 2 0x35ddfdf 31 0x12d021e370a361e321930052f322c28243222061d241a0a190618020f6e1b]⟩,⟨2,45040,0x1001010111021,[.raw 2 0x1f7757d 31 0x1e370a361e321930052f322c28243222061d241a0a190618020f6e1b012d02]⟩,⟨2,68956,0x1001210111001,[.raw 2 0x1f7757d 23 0x5340530052f052c0a240a22021d041804171413012d02]⟩,⟨2,3059,0x1012010000111,[.raw 2 0x1df7fd5 8 0x134020131020b04]⟩,⟨2,63486,0x1021010000111,[.raw 2 0x1f77fd5 30 0x1340255374b365532193132303c2c0228782478224e2006100a0f028e19]⟩,⟨2,66992,0x1100102111100,[.raw 2 0x17df55f 8 0x137020204013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11358.length) := [(13809,0,0),(27735,0,1),(27710,0,2),(27772,0,3),(27736,0,4),(27568,0,5),(27557,0,6),(27525,0,7),(27541,0,8),(27559,0,9),(27630,0,10),(27615,0,11),(27628,0,12),(55532,0,24),(13432,1,1),(26837,1,2),(26581,1,3),(26859,1,4),(27933,1,5),(27974,1,6),(28262,1,7),(28218,1,8),(28058,1,9),(27585,1,10),(27562,1,11),(27385,1,12),(13447,2,2),(26560,2,3),(26792,2,4),(27959,2,5),(28028,2,6),(28279,2,7),(28220,2,8),(28038,2,9),(27596,2,10),(27595,2,11),(27404,2,12),(0x9b873e,2,34),(0x161f63,2,45),(13107,3,3),(26556,3,4),(28127,3,5),(28116,3,6),(28529,3,7),(28442,3,8),(28236,3,9),(27524,3,10),(27561,3,11),(27328,3,12),(0x115a12,3,34),(0x46376,3,45),(13403,4,4),(27989,4,5),(28003,4,6),(28313,4,7),(28225,4,8),(28094,4,9),(27564,4,10),(27569,4,11),(27396,4,12),(0x10158d,4,35),(0x1a9369,4,52),(13747,5,5),(27447,5,6),(27321,5,7),(27386,5,8),(27416,5,9),(27627,5,10),(27641,5,11),(27755,5,12),(13718,6,6),(27308,6,7),(27312,6,8),(27420,6,9),(27623,6,10),(27641,6,11),(27739,6,12),(13522,7,7),(27134,7,8),(27212,7,9),(27669,7,10),(27668,7,11),(27794,7,12),(13575,8,8),(27294,8,9),(27619,8,10),(27640,8,11),(27811,8,12),(13678,9,9),(27672,9,10),(27657,9,11),(27734,9,12),(13801,10,10),(27587,10,11),(27592,10,12),(13803,11,11),(27603,11,12),(0x3d1756,11,45),(13777,12,12),(0x147b8b,12,33),(0x1d55ca,12,34),(0x55362,12,44),(47419,12,52),(22148,12,53),(0xdb4a8,12,54),(11658,13,48),(0x8ad2b,14,47),(79383,15,34),(0x366b4,15,44),(0x2384b,15,47),(0x48fcb,15,54),(0x7c8de,18,36),(0x1c7f9,18,47),(0x2c771,18,55),(15677,22,34),(38070,22,47),(0x6fd95,23,44),(0x5903d,24,34),(40310,24,44),(0xc4eca,24,45),(64495,24,46),(0x627e4,24,47),(0x536f4,24,48),(29241,24,54),(69065,25,44),(0x48cc8,25,50),(0x25040,25,52),(0x7e535,26,35),(5252,26,40),(66847,26,44),(0x753b1,26,47),(0x32e8f,26,54),(0x55430,28,47),(82202,29,46),(0x731d6,29,48),(0x8634a,29,56),(0x2136a,31,47),(0x3ce77,32,34),(0x1343a5,32,36),(0x41bbf,32,51),(56891,32,54),(0x39e8c,32,55),(0x96f76,33,45),(85446,33,47),(0x3ecd7,33,55),(0x2b805e,34,35),(0x156c72,34,46),(0x290ab9,34,51),(0x2d00e,34,55),(0x408cfb,35,36),(0x236857,35,44),(0x1d8cb6,35,54),(0x56295f,35,55),(0x2d29e,36,40),(0x9bea0,36,44),(0x34f7a6,36,45),(0x29d72b,36,52),(956,40,52),(0xa22f5,44,46),(0x168072,44,51),(0x47961,44,55),(0x3d164,45,45),(0x49da2,46,51),(43425,46,54),(0xbae6f,48,51),(0xfea62,48,54),(0x1f826,50,50),(3403,51,51),(0x1cd263,51,56),(0x52661,52,52),(0x2bac5,53,53),(0x1daea,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1081,![4,-28,-29,-40,-30,13,14,25,22,17,-2,-2,-9]),(0x238f1,![2,0,-1,2,0,0,-2,3,0,-3,2,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t11358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11358

namespace W113Vega13.C00.N11359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x15838041d3676c0f91512,0x110012000110,[.raw 2 0x35f7fd7 19 0x1330205360535053002180217021604120f0f]⟩,⟨2,0xe9ac7b013b561626abfd16,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201380134013106]⟩,⟨2,0x10b06465fa07a045f21b1a6,0x112011000011,[.raw 2 0x35f5ff5 14 0x134013201300601380134013106]⟩,⟨2,0x4361e04f3b71331f053482c,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d0205340530052f052c0a240a22021d041804171413]⟩,⟨2,0x1032ca8c37b5383e70c5d6a,0x1002100111100,[.raw 2 0x1fdf55f 14 0x138013401310601340132013006]⟩,⟨2,0xdd3550802370a175759aa2,0x11011002011,[.raw 2 0x3d75ff5 10 0x131012e012c06013802]⟩,⟨2,0x164d60286f967e3b8467c5c,0x1001010111021,[.raw 2 0x1f7757d 31 0x5380f37053614321430232c14241e22041d161a08190418020f461b012d02]⟩,⟨2,0xf9af8cd5798da1a098892e,0x110101001021,[.raw 2 0x35ddf7d 29 0x130012d012c060a380536053405330532052d0a22021a041904180f15]⟩,⟨2,0xbc650590dff7c06df05880,0x11011020011,[.raw 2 0x3d75ff5 8 0x136020704013802]⟩,⟨2,0x31e3a636092a8a45bde1f2,0x1001010110120,[.raw 2 0x1f775df 29 0xa380536053405330532052d0a22021a041904180f150130012d012c06]⟩,⟨2,0x1149e640be01a7fe84a7ca8,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x136ca033cf393d86e819e02,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380201340132013006]⟩,⟨2,0x1d45d49787fff960a3b5366,0x1110010002110,[.raw 2 0x15f7fd7 14 0x1380133012c0601340131013006]⟩,⟨2,0x34e92d25d31ab7b23d2494,0x1101112001,[.raw 2 0x3f5d5fd 14 0x134013101300601380133012c06]⟩,⟨2,0x20d861ad1a2ac55e1b8fd8c,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x12a443b93425dfd624d5ce,0x120101111000,[.raw 2 0x37dd57f 30 0x55374b365532193132303c2c0228782478224e2006100a0f028e19013402]⟩,⟨2,0xe49ddf6ce88174c569c3b4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x134020131020b04]⟩,⟨2,0x11cdc3b238556ec7740b4f4,0x1021010000111,[.raw 2 0x1f77fd5 30 0x1340255374b365532193132303c2c0228782478224e2006100a0f028e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11359.length) := [(0xafae5c638ba5722a739538,0,40),(0x13a41b2285410e5e74e8b06,0,42),(0x42a8eee8cc7d5825daa6eae,13,44),(0x5efa387a93985809046f0a2,13,54),(0xa24dbf408197a0658473a8,14,47),(0x871dbc331f670b4e0c122c,15,26),(0xfaa5d13d6282e25fe57dc0,16,51),(0x122e1129f35509ae793be58,17,56),(0x1f0dc4a75027f7b05c917e8,18,18),(0x962cf9b4bb7c34bc68f8a86,18,50),(0x306372f638064344a750e5a,18,53),(0x10d134c222108e7ba8c1a8a,19,45),(0x4b0eecc1f2571bb1626118a,19,56),(0x55df1a3b45231b1b0c627c,20,35),(0x940e7ce1971c116dc5cc62,20,48),(0x5e45bff072a59c295eeac,21,34),(0x552de857e19d83ff546f972,21,44),(0x178f3c12263ec686876f684,22,35),(0xa8901ed0156b7782002a5ec,22,36),(0xcd938e88e9b96435997d1a,22,44),(0x21a8000020744d7124fe24,22,51),(0x331579b9a619756f0ecd4,23,40),(0x2028c9466ef4cccd8cdbe56,23,53),(0x30b8fb84eaf60cb7545f86c,24,24),(0xef02dc6c8cba768b11d7bc,24,40),(0x662fcb229ee159c7959166,24,42),(0x243772e6466c817893c3754,25,44),(0x19c8c7830838d079ce9053e,25,53),(0x68dfa38c02977ac6bb2f8b4,25,54),(0x115bfdbfec7b9b1e2c0ae664,26,35),(0x47473c094acaf8b0f7fb01a,26,44),(0xfddd1ef2387049690eab30,26,54),(0x81c194a744fccd245207b52,26,56),(0x240c0d9fdc69d31987088bc,27,29),(0xee247fb3a44bac26661bc,29,29),(0x1cc6a0fdab50e6ffccb5708,30,34),(0xa5386b0b57ad26251def58,30,44),(0x7dfdbc2b3f5de8ef717c980,30,54),(0x828cb42b5f0c908854e17f4,31,34),(0x589e7c99d4d9082b3bebcc4,31,36),(0x4ea2b142e176c1ab6f17024,31,44),(0x903d78f5704fd16900f79e,31,48),(0x871dbc331f670b4e0c122c,32,32),(0x7ad49beb2defa5e728c0f90,32,36),(0xd6039ed3b27425cb4489dc,33,33),(0xb66eeb3e86c9d184c9dd7b0,33,34),(0x5ce17d17e4bf1f4dff778ce,33,44),(0x9a4f4bb1e92983dc61cf3a8,33,51),(0x3e25de9131e839dbb0bf30c,33,56),(0x28611752a10730d82336fc0,34,38),(0x358489be3f28807c5083c,34,42),(0xb46e2776e5b1b87a21cca4,35,39),(0x211056d53ba6b99a8c9c606,35,41),(0x1406fd5a1f4019f1e0b05a0,36,38),(0xdb65931820ab3f245403dc,36,40),(0x369fca9ce76a278e77061a,36,42),(0x14b4ba8a45eedb4ecbb8e33,38,44),(0x3802599b122a62d97bcaee,38,48),(0x956ecd083f4b95580e167,39,49),(0x1814f72453b2837791277ce,39,51),(0x425fa6a87b707164efe04a,40,44),(0x90deeb7a36291e32aa9620,40,46),(0x2293f30c264561c2c787e99,40,48),(0x119185c5ec162473165287,40,49),(0x12604c68e3f08f76dc62325,40,54),(0x8fd25ceb91d34afd3fdc0e,41,46),(0x9a0e73df515fd514bc3063,41,51),(0x2fa7789624fa9d22a515f8,41,52),(0x1d98bc797d42898a9ac7b0,41,54),(0x47d706e3f364803b113f74,42,52),(0x786f7cf28f9d00964c69c5,49,49),(0x6649355386f6e4915886af9,53,55),(0x63e2516b4fc515640b668db,55,55),(0x10276cde02da546b1441635,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11359

namespace W113Vega13.C00.N11361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,17964,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x1c6eb,0x1012010000111,[.raw 2 0x1df7fd5 10 0x134020131012f012d06]⟩,⟨2,38143,0x1001010111201,[.raw 2 0x1f7757d 10 0x1360134013006012d02]⟩,⟨2,0x2bcd5,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360130012d06]⟩,⟨2,21762,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201360130012b06]⟩,⟨2,0x46cd2,0x110201000110,[.raw 2 0x35fdfd7 32 0x12d0219351e340a301e2c0128642432220a1d081a0219181812170a1201821b]⟩,⟨2,87317,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201360134013006]⟩,⟨2,0x2233f,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1360224040135012d012b06]⟩,⟨2,46725,0x111021000011,[.raw 2 0x357dff5 12 0x135012d012b060136022404]⟩,⟨2,22031,0x100102111100,[.raw 2 0x37df55f 10 0x1360130012d06012b02]⟩,⟨2,40089,0x100120111100,[.raw 2 0x37df55f 12 0x1360135012d022408012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11361.length) := [(31050,0,0),(62435,0,1),(62322,0,2),(62376,0,3),(62458,0,4),(62311,0,5),(61966,0,6),(62118,0,7),(62132,0,8),(62028,0,9),(62439,0,10),(62011,0,11),(62059,0,12),(0xed17f,0,47),(30518,1,1),(62466,1,2),(62054,1,3),(62175,1,4),(61706,1,5),(62577,1,6),(62839,1,7),(62414,1,8),(62745,1,9),(62433,1,10),(61829,1,11),(62020,1,12),(30461,2,2),(62121,2,3),(61973,2,4),(62709,2,5),(63337,2,6),(62125,2,7),(62124,2,8),(61672,2,9),(62084,2,10),(62077,2,11),(62465,2,12),(0xe2983,2,34),(0x322bbd,2,53),(31018,3,3),(61823,3,4),(62220,3,5),(62418,3,6),(62327,3,7),(62355,3,8),(62432,3,9),(62025,3,10),(62468,3,11),(62377,3,12),(30308,4,4),(63069,4,5),(62071,4,6),(62102,4,7),(62677,4,8),(62531,4,9),(62029,4,10),(62811,4,11),(62241,4,12),(0x1ff76d,4,35),(30546,5,5),(62515,5,6),(62649,5,7),(62109,5,8),(62646,5,9),(61903,5,10),(62307,5,11),(62556,5,12),(30365,6,6),(61884,6,7),(62371,6,8),(62421,6,9),(62528,6,10),(62408,6,11),(61789,6,12),(30932,7,7),(62150,7,8),(61995,7,9),(62200,7,10),(62414,7,11),(62243,7,12),(31045,8,8),(62002,8,9),(62174,8,10),(62167,8,11),(62320,8,12),(30760,9,9),(62556,9,10),(61764,9,11),(62048,9,12),(30713,10,10),(63045,10,11),(62922,10,12),(30555,11,11),(61586,11,12),(30794,12,12),(0xfc386,12,26),(0x7a493,12,46),(0x81b4b,12,47),(0x38cef,12,53),(0x25b82,13,44),(0x2425b,13,48),(0x26151,13,51),(0x5cbf0,14,44),(96478,14,51),(91259,15,48),(97888,15,52),(73003,17,44),(0x7ac67,17,45),(0x1bd5f,17,53),(25298,18,18),(0x18785,18,25),(20902,18,45),(7046,18,51),(29988,24,53),(0xb1d50,25,35),(5794,25,40),(0x5a510,25,44),(97838,26,32),(0x1a6cd,26,44),(0xca8a0,26,45),(12405,29,32),(0x5bce7,29,35),(0x7b4ab,29,36),(0x219b2,29,48),(69479,30,44),(0x52c8b,31,44),(0x1d8cd,31,45),(35151,32,33),(0xa14eb,32,34),(0x22d456,32,36),(0x8bf00,32,44),(0x2e5f1,32,48),(0x366de,32,53),(10879,33,33),(0x653c1,33,35),(23880,33,44),(0x71301,33,45),(0x2197a,33,54),(0x21676,34,36),(0x370beb,34,46),(0x1b2e14,34,48),(0x2b4a7,34,49),(0x106535,34,52),(0x4774c6,34,54),(0xc3714,35,35),(0x1e33fe,35,44),(0x4d8efa,35,45),(0x5b7d0,35,49),(0x12cc89,35,51),(0x20a8af,36,36),(45324,36,40),(0x2701e,36,46),(0x543770,36,52),(0x2270c,36,53),(2458,40,48),(0x11697b,43,51),(0x9d6d7,44,46),(0x25016,44,47),(0x62850,44,53),(0x1a7433,45,45),(0x11e191,45,51),(0x305af,47,52),(0xac01c,48,48),(0x10d66c,48,50),(0x54cf7,50,51),(0xd3e19,52,52),(0x3113e,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(831,![8,-40,-5,-12,-36,12,11,16,17,12,17,-16,-18]),(600,![12,10,-16,-15,-37,6,14,-4,5,13,-33,40,27]),(364,![1,-9,40,-1,-5,-13,-34,2,7,25,-4,16,-2]),(457,![7,-26,1,-4,25,-40,30,20,-4,13,-13,-1,15])]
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
theorem conclusion : AffineWireTree.Solves t11361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11361

namespace W113Vega13.C00.N11363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xea1bf048a0017fb10,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xcd24a176695099252,0x1012010000111,[.raw 2 0x1df7fd5 10 0x134020131012f012d06]⟩,⟨2,0x141b9982e90ad30098,0x120101000011,[.raw 2 0x37ddff5 17 0x136020534052c0a2304200418020d0a0d]⟩,⟨2,0xe8585a42d4c903344,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x293ab1f18a90eada,0x1210111100,[.raw 2 0x3f7755f 25 0x5360535053405330a31052e0a22022108180f130136020c04]⟩,⟨2,0x819055ed714f74a80,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x181445b589ef71078,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x53e4eac22d3166730,0x1112010000111,[.raw 2 0x15f7fd5 10 0x134012f012d06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11363.length) := [(0x76ca8b5f0f00140e48,12,17),(0x130a0cf7b15da6e714,12,19),(0x519c2a0c9b5dab78a0,12,26),(0x3114e2d3bc75e40e48,12,33),(0x9c715c97915ff36b8,12,49),(0xd837734607706789a,12,53),(0x3744ed9bc967d1388,13,17),(0x88c3efa5d1a08e824,13,33),(0x1065552e6bae75f0e0,13,53),(0x470110e5a479c2188c,14,34),(0x113fe94416dafc818a,14,51),(0xad7a32bd5ff026d34,15,24),(0x802bdff4aadc86d28,15,31),(0xfd4b28af1b35c9478,15,32),(0x21019bebfa10db954,15,33),(0x36deabf7175a29886,15,45),(0xdf83c65fd4ac28f18,15,46),(0x41f3e58dca724a2fa,15,49),(0x47dc761454a4c829c,15,51),(0x4b3be95151355bfb24,15,52),(0x486ae3af053850a04,15,53),(0x119574ec031774b4,17,47),(0x9f0842258c516fd00,17,50),(0x46c3b9aa057cd441c,18,25),(0x63ac08718a2f0cbd2,18,47),(0x8486ef824607032e4,18,50),(0x1ba595141fad6f0608,21,44),(0x25d079688513bf65e2,21,51),(0xe8372db8220eb1e28,22,34),(0x6a26041ed916119ac,22,53),(0x8a0630c0f8cb7b7dc,22,54),(0xddfbedbf651e329d2,23,44),(0x20dae710bbd7f6712,23,55),(0xd4a57ad2b38cb1f04,24,24),(0x4b8e2e02fc2f55818,24,32),(0x17e4709cc573f01c74,24,50),(0x1c10bde867189a11ca,24,51),(0x24253a2afaecf4fd4a,24,55),(0x81fb8a5e4d41ad234,25,32),(0x134470bca02e2465aa,25,55),(0x4ff2ec51e99c7ecc44,26,35),(0x1a77383619b6bb2f72,26,44),(0x1710b676f3a4d9a782,26,51),(0xdef4d6ea0793412e6,26,54),(0xa2b27a554feac844c,27,35),(0x84cdc295a5e0e098,27,44),(0x58f496eaf39dc9558,28,34),(0x66785e21af28361ec,28,35),(0x65737341b31d02b1c,29,29),(0x1dcb7fe517b1017770,31,35),(0x12051edf4d5243793e,31,51),(0x7eb25cf40e062c02e,31,55),(0xf04d7f5aafa9bc950,32,34),(0xad098f022283b2bcc,32,36),(0x899a4bcf813b6927a,32,53),(0x59b3afa63f6cbc2bc,33,33),(0x5d4396ad468493080,33,34),(0x5c8524c34ed0ed97a0,33,35),(0x1feadf62509d3843d6,33,44),(0x2201d0f08b0d27592,33,47),(0x35bb3772281837dd06,33,51),(0x22f9dbb895e18cef4c,33,54),(0x9c55c83a34283c4e,35,40),(0xbbda04a7d1aefe9fe,35,41),(0x380ca6c1dff37848a,35,53),(0x179ed9f6da729a382,36,38),(0x3983478592dae9ac6,36,40),(0x1076fd336512736c0,40,49),(0x1c15200e78a554c4f,40,54),(0xd647fda0e869f6f0,41,44),(0x746cd378956bd825,42,44),(0x21a6b82aa635ad418,42,51),(0xee93b9489c3f0699,42,55),(0x2a89c1d4cf97bfe49,44,46),(0x1771654f66ab90ea0d,44,48),(0x1966066842579971e0,44,53),(0x2f134c926187600db5,44,55),(0x1281f3f638d7a0cab0,46,51),(0xb3af1c054528d8869,49,49),(0x33b3f508df66c37cd,49,50),(0x74a2bdaf85e62b23f7,51,52),(0x3124d6bb3f89d7cd40,52,52),(0x2c9d0b8b0153b2b5c4,52,55),(0x3ef59cc83e2d01eaa5,54,55)]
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
theorem conclusion : AffineWireTree.Solves t11363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11363

namespace W113Vega13.C00.N11364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3fdbf81d6d8d94,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x32887f551c55b8,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x199b67e307b184,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020a3705310530052f142c021d061a0819040f0a042315]⟩,⟨2,0x4b13f3f08b9530,0x1012010000111,[.raw 2 0x1df7fd5 23 0x13402053705350a320f310530021d02120411020f1e13]⟩,⟨2,0x4e9ff32911b46c,0x110101000021,[.raw 2 0x35ddffd 25 0x1360205370533052d0a2c0a23021a02190418021114040f15]⟩,⟨2,0x1387eed83390dc,0x1112010000111,[.raw 2 0x15f7fd5 10 0x134012f012d06013102]⟩,⟨2,0x2caf0931a62164,0x1001010111120,[.raw 2 0x1f7755f 25 0x5370533052d0a2c0a23021a02190418021114040f15013602]⟩,⟨2,0x45096219e7e48,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x2925f8ce287d80,0x1011011000021,[.raw 2 0x1d75ffd 8 0x12b020137020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11364.length) := [(0x5ae68a8f1696660,0,44),(0x26e7e29cf0bc38,2,15),(0x1504e95c808ce80,4,33),(0x8d391856072670,4,55),(0x1065d1e3f2ad778,12,18),(0xc85fef19ea4710,12,33),(0x539a20f9362a4d4,12,55),(0x22246a40851cc,13,13),(0x2706a908eab990,13,17),(0x20e0839851e520,13,18),(0x50cf332a5b048,13,19),(0x33a183f0df730,13,25),(0x1a2707792dc0d0,13,26),(0xa3be3a5d348a0,13,29),(0x1be6c356ff1a4c,13,35),(0x4a8b079a79d994,13,47),(0x38ecd59836f6c6,13,52),(0x2b0fde7b7c17c8,14,34),(0x28252c6e04e920,15,24),(0x9543696f38628,15,26),(0x1f2fb055ce5c10,15,33),(0x96e8d685d4c7dc,15,46),(0x430bf5657317e4,15,49),(0x6d0c5bef0ed4bc,15,51),(0x10e0a4ec87f84a8,15,52),(0xe35a7f5add8e8,15,53),(0x6f49b4ae66fb4,19,35),(0xf57ae0a43aa318,22,51),(0x29a5b35eccc5dc,22,53),(0x2a2b59f844d624,23,44),(0x7d07f5420c1cc,23,54),(0x26578844689ac,24,40),(0x426ebef63669b8,24,50),(0xa2c2519fbdf0f0,25,35),(0x13b86dec5a2a4,25,40),(0x955c95523a79cc,25,44),(0x102eaab2e08120,25,50),(0x412a4fbebf90a4,25,54),(0x285643815d03494,26,35),(0x242474691c976c,26,51),(0x7d786d54e0814,27,35),(0x312a055c8f3ac4,27,51),(0x1053aadbf2ea420,27,54),(0x7e03b39f410404,28,35),(0xcc41018939b78,29,35),(0x6068a367578a04,29,54),(0x133479b2575aa30,32,34),(0x21f9ff4b95ba210,32,36),(0xb5eac79ea77d9c,32,44),(0x47cafd69b15cb4,32,51),(0x319ccc53e88684,32,53),(0x7ca6bd8934b60,32,55),(0x1a8d799010c0708,33,35),(0x8f8dfe119e35b8,33,44),(0xb7a1bdbfb6fcfc,33,51),(0xbca64161ea1b8,33,54),(0x1b99282da43b98,34,40),(0x148569e039be4e8,34,46),(0x32e41d1df9ce1e4,34,52),(0x13dc35d27de2d8,35,38),(0x6aa10e62b470e,35,40),(0xddc5ffba057dc,35,41),(0x9d724a86425f0,36,38),(0x1e81abbdd96e7c,36,40),(0xd9b44db41cbd04,36,44),(0x3cd11c1bb9cac34,36,52),(0x2e1754a400130,38,53),(0x3eba3355b4bfe,40,53),(0x508be193b2c86,42,51),(0xa02aa17433eff1,44,44),(0x2a82df0b9c51e8,44,49),(0xd7981f31309cd1,44,52),(0x7af9c125e36d30,44,53),(0x13bf684c9401df8,46,51),(0x3dd551d55a91ca,46,54),(0xdd6a1af5cf3840,47,55),(0x1219182b1b37bca,48,54),(0xabba63f394ae7c,49,50),(0x1f69a5703dab82,50,53),(0x2b10ddaf849be40,51,52),(0x19d93bf065de7b8,52,52),(0x59eac66b8bdb90,54,54),(0x9ad0d0302277f4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t11364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11364

namespace W113Vega13.C00.N11366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3fe5d,0x11012000011,[.raw 2 0x3d77ff5 12 0x1350200040134020c020206]⟩,⟨2,93055,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x3c84d,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d024b34052f502c02290a241422041d381a081902180210020d01a019]⟩,⟨2,32991,0x1001010111021,[.raw 2 0x1f7757d 30 0x4b34052f502c02290a241422041d381a081902180210020d01a019012d02]⟩,⟨2,0x21314,0x1001210111000,[.raw 2 0x1f7757f 40 0x7d3501e1344b2f01c82c0329022801c8240196221e1d0a1901d2180a1301c80c04a61b012d020004]⟩,⟨2,14633,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013402]⟩,⟨2,54681,0x1100102111100,[.raw 2 0x17df55f 12 0x134020c0202060135020004]⟩,⟨2,0x2059e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,7776,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012b02]⟩,⟨2,18788,0x1100120111101,[.raw 2 0x17df55d 10 0x12f0224020206013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11366.length) := [(14510,0,0),(28929,0,1),(28916,0,2),(29462,0,3),(28868,0,4),(28606,0,5),(28956,0,6),(29179,0,7),(28860,0,8),(29092,0,9),(28980,0,10),(29043,0,11),(28798,0,12),(0x2a3f3,0,15),(15013,0,29),(0x178730,0,51),(14562,1,1),(29046,1,2),(28886,1,3),(29038,1,4),(29385,1,5),(28866,1,6),(28506,1,7),(28931,1,8),(28703,1,9),(29130,1,10),(28985,1,11),(29299,1,12),(14681,2,2),(28583,2,3),(29285,2,4),(29300,2,5),(29020,2,6),(28475,2,7),(28914,2,8),(28812,2,9),(28984,2,10),(29411,2,11),(28478,2,12),(0x7d0782,2,34),(0x22f710,2,47),(15401,3,3),(28861,3,4),(27813,3,5),(29487,3,6),(29205,3,7),(28353,3,8),(29151,3,9),(28993,3,10),(28648,3,11),(28916,3,12),(0x19187d,3,34),(14576,4,4),(29097,4,5),(29062,4,6),(28577,4,7),(28921,4,8),(29139,4,9),(28768,4,10),(29395,4,11),(0xd0fc4,4,12),(37893,4,29),(0x2a1cad,4,35),(15181,5,5),(28357,5,6),(28177,5,7),(29248,5,8),(28396,5,9),(29270,5,10),(29127,5,11),(29568,5,12),(14715,6,6),(28959,6,7),(28780,6,8),(29499,6,9),(28526,6,10),(29101,6,11),(28689,6,12),(15094,7,7),(29143,7,8),(29206,7,9),(28946,7,10),(28606,7,11),(28590,7,12),(14597,8,8),(28864,8,9),(28987,8,10),(28809,8,11),(29126,8,12),(14662,9,9),(28596,9,10),(28721,9,11),(28791,9,12),(0x7f6cd,9,51),(14686,10,10),(29051,10,11),(29078,10,12),(14703,11,11),(28262,11,12),(0xb04af,12,12),(0x5e9d3,12,26),(0x71acc,12,35),(77347,13,18),(21802,13,29),(0x499af,13,35),(74653,14,26),(0xda84d,14,36),(0x21670,14,47),(0x57406,14,51),(0x28759,14,52),(0x61d9e,15,44),(0x40dea,17,34),(13545,17,47),(31072,18,51),(34469,19,29),(0x2903f,23,34),(0x23478,24,29),(0x2c5bf,24,34),(0x1d046,24,35),(0x3ce1e,24,44),(0x3800a,24,45),(0x68e68,24,47),(31821,25,29),(8631,25,32),(0x37492,25,35),(11366,25,40),(0x904a1,25,44),(0x34d9d,25,53),(0x735de,26,35),(28128,26,47),(0x35a35,28,52),(24852,29,33),(0x52339,29,36),(0x7ae50,29,46),(0x410fd,29,47),(0x48934,29,48),(69589,32,34),(0x1e001d,32,36),(46161,32,52),(18735,33,34),(0x6d708,33,45),(0x8d513,34,44),(0x218f6e,34,46),(0x102364,34,49),(0x25b920,34,51),(0x29b297,35,36),(0xd05ef,35,44),(0x14d908,35,47),(0x2e6d1b,35,52),(1437,36,40),(0x3706e6,36,44),(0x5925d,36,45),(31947,40,44),(21131,40,52),(0x15aed9,44,46),(0x13c993,44,47),(0xac395,44,51),(0x93fcb,44,53),(0x49aa9,45,48),(0x3d544,45,51),(0x61aa8,45,52),(441,47,47),(0x131f72,51,53),(98696,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(469,![21,-27,-16,-23,-40,9,8,21,23,1,-5,-2,-8]),(469,![23,-5,-5,-2,13,4,3,4,-11,-40,30,-18,-8]),(2255,![4,16,10,35,14,3,10,-40,-22,-6,4,9,10]),(1087,![21,-2,1,11,-1,2,-18,16,-9,-40,40,2,-26]),(1112,![10,-11,-10,36,-4,-40,17,22,-9,17,-9,-5,-16]),(360,![2,4,-20,15,-16,2,-9,7,2,-7,9,-26,40])]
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
theorem conclusion : AffineWireTree.Solves t11366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11366

namespace W113Vega13.C00.N11368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xbb358bd,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x145dcdb5,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,0x7de126b,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d024b34052f502c02290a241422041d381a081902180210020d01a019]⟩,⟨2,0x4adc94,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013402]⟩,⟨2,0x74aa78f,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012b02]⟩,⟨2,0x59e92c8,0x1001010111021,[.raw 2 0x1f7757d 30 0x4b34052f502c02290a241422041d381a081902180210020d01a019012d02]⟩,⟨2,0x4602c93,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020131020c04]⟩,⟨2,0x2174da4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11368.length) := [(0xf3141,0,0),(0x1e69e1,0,1),(0x1e672b,0,2),(0x1e696e,0,3),(0x1e68da,0,4),(0x1e656c,0,5),(0x1e6619,0,6),(0x1e6299,0,7),(0x1e62ca,0,8),(0x1e65c8,0,9),(0x1e64e2,0,10),(0x1e67fe,0,11),(0x1e67b9,0,12),(0x33376643,0,15),(0xb6713ea,0,47),(0x11b98a9a,0,50),(0xf2f06,1,1),(0x1e63b8,1,2),(0x1e6271,1,3),(0x1e6159,1,4),(0x1e678f,1,5),(0x1e6610,1,6),(0x1e6d20,1,7),(0x1e6c61,1,8),(0x1e64d8,1,9),(0x1e69c0,1,10),(0x1e6240,1,11),(0x1e63b4,1,12),(0xf31e1,2,2),(0x1e6480,2,3),(0x1e65c1,2,4),(0x1e665a,2,5),(0x1e65e2,2,6),(0x1e6925,2,7),(0x1e6831,2,8),(0x1e6555,2,9),(0x1e67e6,2,10),(0x1e63c7,2,11),(0x1e64b1,2,12),(0x27bb4b659,2,34),(0x748b2762,2,50),(0x30afc7ab,2,52),(0xd3b6e484,2,54),(0xf30fe,3,3),(0x1e6311,3,4),(0x1e6775,3,5),(0x1e66e2,3,6),(0x1e68b8,3,7),(0x1e6a22,3,8),(0x1e6437,3,9),(0x1e68f3,3,10),(0x1e6489,3,11),(0x1e625b,3,12),(0xf3074,4,4),(0x1e6707,4,5),(0x1e66c7,4,6),(0x1e6a58,4,7),(0x1e69f8,4,8),(0x1e64af,4,9),(0x1e67d6,4,10),(0x1e64a9,4,11),(0x1e6509,4,12),(0x500b7273,4,34),(0xf3281,5,5),(0x1e65cc,5,6),(0x1e652f,5,7),(0x1e649d,5,8),(0x1e67cd,5,9),(0x1e646e,5,10),(0x1e6729,5,11),(0x1e67f8,5,12),(0xf32f8,6,6),(0x1e6632,6,7),(0x1e6599,6,8),(0x1e6734,6,9),(0x1e6594,6,10),(0x1e65ea,6,11),(0x1e66fe,6,12),(0x53b85ead,6,29),(0xf2f6b,7,7),(0x1e6114,7,8),(0x1e674b,7,9),(0x1e62b8,7,10),(0x1e6b10,7,11),(0x1e67ae,7,12),(0xf3043,8,8),(0x1e67a2,8,9),(0x1e62c1,8,10),(0x1e683c,8,11),(0x1e690d,8,12),(0xf3106,9,9),(0x1e6938,9,10),(0x1e6487,9,11),(0x1e633f,9,12),(0xf3111,10,10),(0x1e695b,10,11),(0x1e699e,10,12),(0x513f309,10,25),(0x7b8e20cf,10,36),(0x47b8f2eb,10,54),(0xf306a,11,11),(0x1e6472,11,12),(0xf30f1,12,12),(0xc5323,13,25),(0x2158284f,13,44),(0x77c157,14,19),(0xb5928fd,14,25),(0x296d836e,14,36),(0x723ed10,14,54),(0x61abbe6,15,25),(0x2ae92b6,17,45),(0xc39833,21,54),(0x2aba474,22,54),(0x480785d,24,28),(0xbca7558,24,32),(0x4d23874d,24,35),(0x1a9a2b,24,40),(0x18f899c8,24,45),(0x6695c26,24,53),(0x563c3e8,24,54),(0xe887a14,25,35),(0x3ee2a7,25,38),(0x2ad7f9,25,40),(0x1037ac2e,25,44),(0xcb1f709,25,51),(0x16412248,26,34),(0x38ae661,29,32),(0x96c2a0,29,33),(0x18283557,29,35),(0x4080fec,29,36),(0x21e2df,29,43),(0x4f6567f,29,44),(0x682986c,29,45),(0x1a407dc6,29,48),(0x205ef730,29,51),(0x246aa92,29,52),(0x104c645c,29,53),(0x1c640b80,32,34),(0x14dd8076,32,36),(0x454bae5,32,45),(0x216982ed,32,52),(0x20800bad,32,54),(0xbe84719,33,34),(0x289bc603,34,35),(0x582871d7,34,43),(0x9110cde1,34,44),(0x5989fc,34,46),(0xa12cc46,34,49),(0x455bdc82,34,51),(0xd1be196,35,36),(0xbf94b1c,35,51),(0x127fd28e2,35,52),(0x4e9f2f53,35,54),(0xc1e7d39f,36,44),(0x2dc00337,44,46),(0x3bfb01da,44,47),(0x7a5b112,44,50),(0x9e1ce82b,44,51),(0x2e288955,44,52),(0x252be1f,45,45),(0x671d0f50,45,51),(0x1b240a3f,45,52),(0xd006d1d,45,53),(0x12b0f3c1,45,54),(0x31fd5ab,49,51),(0x7f35b51,49,53),(0x1f3953bf,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e66c,![29,-40,-7,-29,-30,11,2,34,33,-8,21,-22,-20]),(0x80827,![14,-11,6,-5,-29,-12,2,2,13,24,-29,40,25]),(0xe3f93,![0,33,37,14,12,-6,-6,-40,-29,29,-31,23,17]),(0x2584ae,![2,8,9,-40,-3,-2,-2,20,-4,2,-2,9,17]),(0x27e54a,![16,7,-14,-2,9,15,15,2,-40,-8,5,-11,-1]),(0x200293,![5,-16,-8,29,1,-17,-17,37,-10,36,-16,-33,40]),(0xdd011,![23,-4,-28,-18,40,-7,-7,-8,14,36,-2,8,-19])]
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
theorem conclusion : AffineWireTree.Solves t11368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11368

namespace W113Vega13.C00.N11370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,66805,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x3144d,0x110101000120,[.raw 2 0x35ddfdf 19 0x12d02053705351e34232c0129141a02193c0f]⟩,⟨2,0x20122,0x1001210111000,[.raw 2 0x1f7757f 38 0x323601c8343232192f01e12c0429012801962464220a1d0a1901b4180a0d03db1b012d020004]⟩,⟨2,63331,0x1001010111021,[.raw 2 0x1f7757d 19 0x53705351e34232c0129141a02193c0f012d02]⟩,⟨2,0x4e304,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350133013106]⟩,⟨2,33952,0x2100100111101,[.raw 2 0x37df55d 10 0x1350201360133012c06]⟩,⟨2,24465,0x1200100111101,[.raw 2 0x1fdf55d 6 0x13502013202]⟩,⟨2,15331,0x100102111100,[.raw 2 0x37df55f 10 0x1350133013106012b02]⟩,⟨2,57142,0x2110010001111,[.raw 2 0x35f7f55 10 0x1350133012c06013602]⟩,⟨2,15439,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1350133012c06013102]⟩,⟨2,70107,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11370.length) := [(3015,0,0),(6845,0,1),(6932,0,2),(6640,0,3),(6744,0,4),(5628,0,5),(6445,0,6),(6676,0,7),(6789,0,8),(7667,0,9),(5534,0,10),(7478,0,11),(7218,0,12),(0x122923,0,13),(0x3cca84,0,34),(0x2b483f,0,51),(2488,1,1),(6318,1,2),(5534,1,3),(6043,1,4),(6550,1,5),(6772,1,6),(8349,1,7),(7685,1,8),(6564,1,9),(6867,1,10),(5873,1,11),(6759,1,12),(3078,2,2),(6405,2,3),(6195,2,4),(7448,2,5),(6739,2,6),(6710,2,7),(6541,2,8),(5663,2,9),(7254,2,10),(5884,2,11),(6374,2,12),(0x247ba,2,29),(0x4b6545,2,34),(2928,3,3),(6197,3,4),(6134,3,5),(6736,3,6),(7876,3,7),(7580,3,8),(6929,3,9),(6452,3,10),(6412,3,11),(6776,3,12),(3082,4,4),(6775,4,5),(6757,4,6),(7229,4,7),(7065,4,8),(6243,4,9),(6772,4,10),(6262,4,11),(6563,4,12),(2762,5,5),(6226,5,6),(7383,5,7),(6840,5,8),(8193,5,9),(4973,5,10),(7593,5,11),(8050,5,12),(3258,6,6),(6466,6,7),(6584,6,8),(6979,6,9),(6304,6,10),(6910,6,11),(6665,6,12),(2110,7,7),(5011,7,8),(5790,7,9),(7093,7,10),(6779,7,11),(5848,7,12),(2875,8,8),(6190,8,9),(7016,8,10),(6762,8,11),(5815,8,12),(2219,9,9),(8507,9,10),(5219,9,11),(5054,9,12),(2317,10,10),(8094,10,11),(7981,10,12),(0x49b5c,10,51),(0xf5984,10,52),(2655,11,11),(5495,11,12),(0x4c390,11,55),(2849,12,12),(14969,13,14),(20698,13,25),(0x389bd,13,46),(61439,13,47),(0x28282,13,55),(0x2fcc8,14,36),(0x61a48,14,52),(0x4a6b7,14,55),(0xfcf61,15,44),(0x4572b,15,46),(45091,15,55),(0x3a3b8,16,44),(0x6564c,22,51),(79791,23,44),(0x18a18a,24,34),(0x2fca6,24,51),(0x134a23,25,44),(0x5df46,25,54),(678,26,29),(23871,29,32),(0xc32cd,29,35),(0x7b1f5,29,36),(0x66f28,29,45),(0x1af70,29,46),(93569,29,48),(0x28e7b,29,52),(0x43818,29,53),(0x31ae1,31,34),(0x690c5,32,34),(0xde196,32,36),(0xad940,32,52),(0x56a35,32,55),(0x61172,33,34),(26607,33,51),(0x58071,34,34),(0x8bb68,34,45),(0x35bec8,34,46),(0xba9bb,34,53),(0x9e3ea,34,55),(0x11a0ef,35,36),(0x1638a7,35,44),(0xc7b08,35,47),(0x3b9f78,35,52),(0xe9d22,35,53),(0x15cf08,35,55),(0xad196,36,45),(0x8fa97,36,51),(0x19e3a7,36,54),(0x1d161,37,44),(19695,40,44),(1822,40,55),(0xe76e5,44,46),(0xe73c0,44,47),(86361,44,48),(0x851ca,44,51),(0x5522c,45,51),(89961,45,52),(0xbe81d,46,51),(0x765d0,47,53),(0x15c6e6,47,54),(0x33393,47,55),(0x21d86,50,54),(0x62bc6,50,55),(0x1a1cb,51,55),(0x38184,53,53),(0xe5eb0,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(444,![24,-34,-8,-13,-2,17,6,19,11,-22,40,-36,-27]),(55126,![0,1,2,4,4,-1,-1,-2,-2,-1,2,-1,-3]),(11055,![4,0,-1,0,1,0,4,-1,-3,-3,-1,1,2]),(337,![13,-35,-31,-27,-35,24,13,40,29,-36,18,-29,-2]),(515,![15,23,-11,21,3,32,3,-40,-26,-38,31,-16,-28]),(1336,![19,-11,-23,19,6,-37,13,-10,31,11,12,11,-40])]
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
theorem conclusion : AffineWireTree.Solves t11370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11370

namespace W113Vega13.C00.N11371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,66490,0x110201000111,[.raw 2 0x35fdfd5 38 0x12d020004323601c8343232192f01e12c0429012801962464220a1d0a1901b4180a0d03db1b]⟩,⟨2,0x5f8fe,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d024b34052f502c02290a241422041d381a081902180210020d01a019]⟩,⟨2,0x210af,0x1001210111000,[.raw 2 0x1f7757f 38 0x323601c8343232192f01e12c0429012801962464220a1d0a1901b4180a0d03db1b012d020004]⟩,⟨2,20133,0x1001010111021,[.raw 2 0x1f7757d 30 0x4b34052f502c02290a241422041d381a081902180210020d01a019012d02]⟩,⟨2,40413,0x110021000111,[.raw 2 0x35fdfd5 36 0x12e02323601c8343232192f01e12c0429012801962464220a1d0a1901b4180a0d03db1b]⟩,⟨2,0x18f32,0x110012000111,[.raw 2 0x35f7fd5 33 0x12e023c3701af363c341e333c31052d5a2c01270a210c20241a0c180c1101eb1b]⟩,⟨2,0x3a7bf,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350133013106]⟩,⟨2,4454,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11371.length) := [(14672,0,0),(29277,0,1),(29200,0,2),(29372,0,3),(29412,0,4),(29335,0,5),(29379,0,6),(29271,0,7),(29291,0,8),(29174,0,9),(29443,0,10),(29150,0,11),(29139,0,12),(0x3dd57,0,13),(0xf8d4d,0,44),(49483,0,55),(14589,1,1),(29276,1,2),(29064,1,3),(28943,1,4),(29265,1,5),(29106,1,6),(29434,1,7),(29435,1,8),(29667,1,9),(28924,1,10),(29721,1,11),(29646,1,12),(14687,2,2),(29181,2,3),(29083,2,4),(29271,2,5),(29128,2,6),(29401,2,7),(29335,2,8),(29516,2,9),(29049,2,10),(29526,2,11),(29537,2,12),(0x962975,2,34),(0x27c773,2,52),(0x82ba4,2,53),(14187,3,3),(28149,3,4),(29202,3,5),(28980,3,6),(29645,3,7),(29704,3,8),(30054,3,9),(28449,3,10),(30424,3,11),(29917,3,12),(0x1a96e1,3,44),(13938,4,4),(29190,4,5),(28915,4,6),(29780,4,7),(29825,4,8),(30238,4,9),(28259,4,10),(30704,4,11),(30068,4,12),(92655,4,29),(0x14571d,4,46),(14649,5,5),(29311,5,6),(29350,5,7),(29345,5,8),(29266,5,9),(29315,5,10),(29299,5,11),(29248,5,12),(14621,6,6),(29472,6,7),(29456,6,8),(29538,6,9),(29055,6,10),(29693,6,11),(29484,6,12),(14581,7,7),(29145,7,8),(28809,7,9),(29762,7,10),(28653,7,11),(28808,7,12),(0x4c2fd,7,51),(14534,8,8),(28886,8,9),(29729,8,10),(28684,8,11),(28943,8,12),(14320,9,9),(29968,9,10),(28417,9,11),(28781,9,12),(14295,10,10),(30245,10,11),(29774,10,12),(0x9e252,10,34),(0xf56e8,10,51),(14071,11,11),(28691,11,12),(14475,12,12),(0x29b99,13,14),(0x1b690,13,24),(9687,13,25),(23022,13,44),(0x1ab83,13,46),(48900,13,47),(0x376bb,14,44),(84670,14,47),(0x5a503,15,44),(0xbecdd,21,34),(0xc37b2,22,51),(0x1f40a,24,24),(0x1a6a10,24,34),(0x9fea7,24,36),(1193,24,40),(61652,24,50),(0x3a046,24,51),(0x41931,24,52),(0x24346,24,54),(0x22c9d,25,29),(0xf42c6,25,35),(0xeae34,25,44),(0x8cf3b,25,51),(0x7b2b0,25,54),(0x1f50a,25,55),(0x1a1fd,26,29),(0x52410,26,35),(0x55e68,26,44),(0x289ee,27,55),(0x19e92,28,51),(0x20d14,29,30),(0x3834a,29,32),(0x7ad81,29,34),(0x3c16d,29,36),(0x571f5,29,45),(0x6f3ac,29,48),(0x30e9d,29,52),(0x40b46,29,53),(73070,29,54),(28787,30,51),(0x7e592,31,51),(0xcddeb,32,34),(0x2c9ad,32,36),(0x198cb,32,44),(29096,32,51),(80523,32,52),(0x187523,34,43),(0xed10f,34,45),(0x3519cc,34,46),(0x3d67d3,35,36),(0x428095,35,44),(0x12a751,35,47),(0x7c52e4,35,52),(0x309f66,35,53),(0x1315bd,36,51),(0x568d56,36,55),(44477,40,44),(0x88ffc,44,47),(0xfb807,44,53),(0x38dfb,44,55),(52042,45,45),(24042,45,52),(83023,45,53),(64251,45,55),(0xa5880,47,54),(0x1662e3,49,55),(0x77348,50,54),(0xb3ea9,50,55),(0xa7195,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(491,![18,-30,-24,-19,-18,20,7,40,25,-13,18,-33,-36]),(524,![4,-12,-7,-32,-40,-1,-11,16,16,27,-29,38,21])]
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
theorem conclusion : AffineWireTree.Solves t11371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11371

namespace W113Vega13.C00.N11374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x41c21218dab951848,0x1001010111021,[.raw 2 0x1f7757d 27 0xa350a3205310a30142c0a240a22021d0a1a0619020f2317012d02]⟩,⟨2,0x10b8e633ec5f6d3cae,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020a350a3205310a30142c0a240a22021d0a1a0619020f2317]⟩,⟨2,0x40d97c4cb024b4674,0x1001210111001,[.raw 2 0x1f7757d 30 0x1fa343233193201fa2c0729032864240a1b1e196e184617048d17012d02]⟩,⟨2,0x95536f956e93529b4,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0xb23c5ac725028be6,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340132012b06013502]⟩,⟨2,0x353ece48b8afb2622,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350201340132012b06]⟩,⟨2,0xfd12742b23037ff0,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201350131012b06]⟩,⟨2,0x309dd8599b5fc50a8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x9367e8eb43c72c3f0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11374.length) := [(0x95088767f8b4d26b0,2,25),(0x10d59ab9dcd85d5698,4,25),(0x1694eda69f0dbe910,4,40),(0x5eae5e40575ccd08c,13,13),(0x157be029618d3364c,13,25),(0x40c38c7cc104a7170,13,35),(0x8305beeffe13d20c0,13,44),(0xc3ef6140e5e63544,13,47),(0x2261294fa28f7cf46,13,48),(0x11acd26fd37a4d21d4,13,49),(0x47a0acb0f9a2f7a8,14,29),(0x4cfa3f96fc997b94,14,34),(0xe98b902e0aece8528,14,36),(0x1eae718aa5c39364ee,14,52),(0x1af0f14f74c72ea292,15,44),(0x9b83afa83e247c9e6,15,46),(0x262c944ad6f06281a,17,49),(0x1311580e57d9bba308,17,50),(0x3c5ab64ef3cad5b6a,17,52),(0x4b8ee9bf6add538d8,18,53),(0xa1c1d1128c629610,21,34),(0x7eb7bf010ec5e86c8,21,36),(0x18392914298e7e3c4,23,29),(0xef04dd10afcd9f38,24,27),(0x4327c6dc4b663c478,24,29),(0x27fc3f8fb6b7fc0b14,24,34),(0x8738ee4035f094c4,24,35),(0x467a7120db6c3d2,24,40),(0x1c306f051d15571f8,24,42),(0x2306323c280404b0a,24,46),(0x2862c4b9e5aa2a46a,24,50),(0x1810ad9faaf0534b46,24,52),(0x40683bbf28b1d57c8,25,29),(0x27ab937188e80af5c,25,32),(0x3c0e9be59ab59dab2c,25,35),(0xaf325faacc544b7d2,25,43),(0x23c186055b423743b8,25,44),(0xf4baca9689d0e479e,25,51),(0x2ce070ee7e7fd1bacc,26,35),(0x21a9dc875a09cba6aa,26,44),(0x8ab319fab0e0144cc,26,49),(0xa46ff6484be2ebb32,26,50),(0x259a08f28dc960e2a0,26,53),(0x7cd2b0a8e95144b9a,27,46),(0x3917017be76715290,29,32),(0x6aef59c94eba81b24,29,36),(0x11b622aaa67142f2,29,38),(0x1661697fc319f94bbe,29,45),(0xa3ff89d48386addca,29,46),(0x2c0a077ace01bf1742,29,52),(0xa85f5c720c20f389c,29,53),(0x75031810976ec4c9c,31,44),(0x9e528ca2b60df84ba,31,52),(0x272ba9f379d323658,32,32),(0x2d093c10ffb048eb20,32,34),(0x33a2c514c1b4032890,32,35),(0x74e3181cb7157542bc,32,36),(0x1c1a30a7f1a7be6232,32,44),(0x1b0e49d0fefd941138,32,49),(0x8aa2440f2c9877570,32,50),(0x1a2c067d61c918375c,33,35),(0xb2f28e7ac0ed6f22c,33,44),(0x3a3acb7b7dd20e478,33,48),(0x8de80a448fe4e9fa0,33,50),(0x1ad8cd90dc6812750,33,52),(0xea376137cc8171918,34,43),(0x80b1b30af254ed8aa0,34,46),(0x1a4f42d966f46feb0,38,44),(0x15a48db0b64fcaa14,38,52),(0x1477475e92b469,40,40),(0x678b1dc8a692c0f,40,46),(0xe52de51342492246,42,45),(0xb4092ba5497ee2f8,42,46),(0x2cf69ea069a6c77d6b,43,43),(0x2cd4e2ec99f3674a90,44,46),(0x2175f10df2f0b423bd,45,45),(0x3f987673dec5db48c,48,53),(0x10127c9b0e9e062e9e,49,49),(0xa2065d52c41070ada,49,53),(0xed8ac4259e184329c,50,50),(0x22954965ee64a25f8,52,52),(0x1222aa8da11d1ca473,52,53),(0x402bda04d965180a77,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11374

namespace W113Vega13.C00.N11380
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11380.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x11eff9cc7200,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020131020c04]⟩,⟨2,0xf2d634d2b20,0x1012010000111,[.raw 2 0x1df7fd5 10 0x139020131012f012d06]⟩,⟨2,0x172637688eb0,0x110201000110,[.raw 2 0x35fdfd7 34 0x12d021938323503db343233193003db2c112903286424141901dc1801961707e819]⟩,⟨2,0x107ed8951610,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201370131012f06]⟩,⟨2,0x1404bd57ce60,0x1101012000011,[.raw 2 0x1777ff5 27 0x13802053a0a3705330a31052d052c0a240a23082002180a041417]⟩,⟨2,0x117317047e80,0x11011000012,[.raw 2 0x3d75ff7 8 0x135020134020c04]⟩,⟨2,0x1dd797e4c60,0x10102111100,[.raw 2 0x3ddf55f 27 0x53a0a3705330a31052d052c0a240a23082002180a041417013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11380.length) := [(0x98f3074d92a0,1,54),(0xf16d7bcc6c0,4,17),(0x3c5a2169fe80,4,24),(0x249ba93f3b80,4,26),(0x68a09d746ac0,4,32),(0xc0175a1cf20,4,35),(0xe023748e17a0,4,45),(0xc5ca1346b420,4,54),(0xb2b27c2c01a0,4,57),(0xdf0d06ee5b90,12,12),(0x1aebb1f0cc80,12,13),(0x2b227ffabcd0,12,26),(0x9d6424ebac64,12,54),(0x2577ba99bdc0,13,25),(0x67cb8b790f0,13,26),(0x55258dac32a0,13,45),(0x173d73bb8682,13,51),(0x1985fb9dd7c2,13,52),(0x2fa020e3c8ea,13,54),(0xc15daba1020,13,55),(0x1850b9520720,13,56),(0xf38a3332b70,13,57),(0x63ec07ca3b20,14,34),(0x26071e5fcd64,14,44),(0x10a23db947a0,15,45),(0x53f0e479c60,15,51),(0x1f0b0002baa0,15,58),(0x157b7d99f6c0,17,34),(0x117bb4b1440,21,34),(0x164c296f7ad0,22,34),(0x9df37f639a0,24,34),(0x15a55faf7200,24,57),(0x48d92c48870,24,58),(0xfc305f63a60,25,54),(0x79487588e410,26,34),(0x141294c8f09a,26,44),(0x705229b3ba28,26,45),(0x131103c84500,29,32),(0x5190885c43f0,29,35),(0x14b70a5d738,29,40),(0x1372a2414e48,29,48),(0xfc355b2f73c,29,52),(0x100d07d5fd08,29,53),(0x54c6238a280,29,55),(0x229cc264b910,32,34),(0x4100c65b2040,32,35),(0x11e4dd1bf0c0,32,36),(0x2766d6781ba8,32,44),(0x14f2c7fa2e76,33,44),(0x9e71f69cb60,33,54),(0x235b006f8,34,42),(0x3af41dbddf70,34,46),(0x98f99d0f8400,34,52),(0x10294e8c10720,34,55),(0x12e722b68fb10,35,35),(0x1f90926273a60,35,36),(0x9dec9b68e860,35,45),(0xaa01ab710820,35,49),(0x3f3735136720,35,50),(0x113ff484c9c60,35,54),(0x162b9f180d40,36,40),(0x938e0282b080,36,52),(0x403807a71f00,36,54),(0xafb0b0124420,36,57),(0xd941c675fe40,36,58),(0x1ad9ba837db,38,44),(0xdf8f6c938a,40,44),(0x17b35e0df74,40,51),(0xa2f665fdd12c,44,46),(0x3310ac0d3c9e,44,53),(0xb58b860696f,44,55),(0x221a7f67cce7,44,58),(0x19bde4f6735d4,45,45),(0x7f900975e6bc,45,52),(0x4ec2e11b240a,45,54),(0x5c84d8f7a210,45,55),(0x2af073e37d06,47,51),(0x4ae9482fa6da,50,51),(0xdefbe353020,50,58),(0x1cf0071672a9,51,54),(0x4662425aac77,52,54),(0x17309c838059,54,54),(0x38bb0277fc4,57,57),(0x59a7c547a858,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11380 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11380

namespace W113Vega13.C00.N11381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9863dbb07fe239e6c6f7c,0x11021000011,[.raw 2 0x3d7dff5 21 0x13502053a053805360534052d02190418040f0f11]⟩,⟨2,0x4c7688fc0562bbfbc2c4,0x11012000011,[.raw 2 0x3d77ff5 25 0x135021e3a0f370a34052e0a2d0220041a02180a11020f3215]⟩,⟨2,0x15d89a77ef2f6f3be36c4,0x1100120111100,[.raw 2 0x17df55f 21 0x53a053805360534052d02190418040f0f11013502]⟩,⟨2,0x1915d38a37e3c6bdc78c,0x1110012000111,[.raw 2 0x15f7fd5 27 0xa3a0538143705360534052e052d0a22020f060e020d2317013102]⟩,⟨2,0x13d703057dcaaa615586,0x1112010000111,[.raw 2 0x15f7fd5 10 0x139012f012d06013102]⟩,⟨2,0x1e8768d353f3c71da8406,0x1012010000111,[.raw 2 0x1df7fd5 23 0x13902053a0f3414321931052f021d0212041102102813]⟩,⟨2,0x57fcf5845391f0bab3732,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020131020c04]⟩,⟨2,0x2ba5737a74a4163ba32ca,0x110201000110,[.raw 2 0x35fdfd7 34 0x12d021938323503db343233193003db2c112903286424141901dc1801961707e819]⟩,⟨2,0x7e1d877376ae9bca238dc,0x110101000120,[.raw 2 0x35ddfdf 31 0x12d02283a283614310530052f322c32220e1d181a1a190a180410020f781b]⟩,⟨2,0x1796eac37fde6dc54cb44,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13902013a02]⟩,⟨2,0x3127118770f1abdd59110,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x716488032aff2b51282,0x110010001121,[.raw 2 0x35f7f5d 21 0x13602053a05330f2d052c0a23021d041904180a11]⟩,⟨2,0x1b33017619aca1b8b9f90,0x1001010111021,[.raw 2 0x1f7757d 31 0x283a283614310530052f322c32220e1d181a1a190a180410020f781b012d02]⟩,⟨2,0x220b9344f953e5e0ea11c,0x1100210111100,[.raw 2 0x17f755f 25 0x53a053805360534052d02190418040f0f1101350133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11381.length) := [(0xd96f994776546bb7a6d98,4,15),(0x6dbfe3299f4d87376ff0,4,16),(0x7ab231943779c1237b744,13,26),(0x39ef6a92969bc1be9da34,13,29),(0x95094ac361d4ab7133810,13,44),(0xb3aaff94f44c3b6b7a62c,13,58),(0x2c0cc92867f8af8145248,14,34),(0x426daa29d8d2c562ee54,15,15),(0x3e57afbf6442a571e1460,15,32),(0x326f3d732742755256300,15,34),(0xeeac68ed5699ba551f0f8,15,52),(0x13502c620d59f5003edd72,15,57),(0x3af59619cb05ab95801a0,16,35),(0x2354728035d580609fa3c,16,52),(0xdd8ff72206d77a2a30f48,16,54),(0xb5f15d75fc12d2677a382,16,57),(0x10d44f5e70578fef6d360,17,24),(0xa6ddaf946e8246570158,17,29),(0x34d6ce16b22807e4b03ae,17,44),(0x180aafcc6e86c31bd9135a,17,50),(0x88fdb6d85ebec2c77e53c,17,51),(0x4362ca4385570d89022b6,19,52),(0x1ee539374dcbc0afd3830,21,36),(0x4b74b9dda53bf88bc4c0e,22,54),(0x243d044af7b6b68b84a90,24,24),(0x291bddcd04da5190c156,24,42),(0xcb0a1722f5ff4c704b2a,24,52),(0x46c9b5670c5ca5ed2017e,24,57),(0x6e52f9039bdfdc3ae0208,25,32),(0x4f46ce58cd7f0cacaf5b0,25,34),(0x2bae15add1f39d850eb200,25,35),(0x1401799f1d9eaf1e38867a,25,44),(0x1ab8d30ce5243a4f583c2,25,45),(0x3d9ebf3ca1695e16f1c46,25,50),(0x3b07b486ff057740efada,25,57),(0xe17dfceb6af54a842de20,26,34),(0x82f060ea584ae033409dc,26,54),(0xa49e97fcc28bb8b7b5f68,27,45),(0x3791ab81314c9317ae75e,28,58),(0xf9db60948499099b6969e,29,46),(0x14012458e8cb838683d7c2,29,52),(0x2403d6c0e3881d6877e24,29,56),(0x2065c9d6480ba3d2c6cce,29,58),(0xc23a684dd1a6986b24f84,30,35),(0x2f37c803fb425e6b66e88,31,57),(0x2bd46ea19a100a72cff54,32,32),(0x1717205678b160447d3944,32,36),(0x1957f6647fbad524aff19a,32,44),(0x5c0c4dbd66a3e68cb53c4,32,58),(0x2884fedc260c594e11e24,33,34),(0x1ef7c1635cdb5daf830614,33,35),(0x894a114dff12c08913be4,33,44),(0xce159cd44b2aa4d4e57f6,33,45),(0x3083960e476e508a1332e,34,38),(0xa531e4dcc11d6d1e61be0,34,46),(0x63477a37ed8bae6f6970,35,41),(0x194705094fdedc2b8350e,36,38),(0x3bd5f9c7ef68e56f2e854,36,40),(0x8f3bec55c19af2e9f17c,38,44),(0x21cb07ee7fcd6c8ec974,38,45),(0x453f6f77a106fb5025e4,38,51),(0x179d5a6f511e6bb3fe65c,38,58),(0x8f4c2ebdd10d4a817e7d,40,49),(0x2812d80e37035517748e3,40,53),(0x1d5617819ea469c65bfd9,41,45),(0x194ceddf1a6d9b3bdf525,41,55),(0x6951e4d67aba9a2f7c09,42,52),(0x24f5225a21aea23ea9753a,44,46),(0x8365a9bde7dad9deec411,44,48),(0x12d12930e4179a9cef1698,44,55),(0x8ad602083f9f21e9afbae,44,58),(0x1004bd75de579e2ed20597,47,47),(0x15c30bbfef773d3eb1638c,47,51),(0x2a7e50c064729c7eb3eba,49,50),(0x9ee4b8abed6f8622a9fcc,51,56),(0x1d6aae5e5bab2002d0350,52,52),(0x254a33c441a7a44707de5b,53,53),(0x524a8d9521ec73d361782,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11381

namespace W113Vega13.C00.N11382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x68d4245d9f5343c1a408,0x11021000011,[.raw 2 0x3d7dff5 23 0x135020539053805360534052d02190418040f0a0c0f13]⟩,⟨2,0x1077312020ae32f30056,0x11012000011,[.raw 2 0x3d77ff5 21 0x135020f390a370534052d021a0611020f140c1911]⟩,⟨2,0x4d4dafe26566f0cf4c5e,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e0205390a330a32052c0a2402190618020f1411]⟩,⟨2,0x5814a7bb0b91054aed6a,0x1100120111100,[.raw 2 0x17df55f 23 0x539053805360534052d02190418040f0a0c0f13013502]⟩,⟨2,0x295b94cb67cdd4fe39d4,0x110201000110,[.raw 2 0x35fdfd7 35 0x12d0219393238643507cf34643307b62c2229062801c824281903ae1802b6170fd019]⟩,⟨2,0x8a7f19db26a10caa6f18,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d024b39052f502c02290a241422041d381a081902180210020d01a019]⟩,⟨2,0x7c926b1e13fbabea6a10,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020204]⟩,⟨2,0x2496c0adf3597cb7e4b4,0x1110010002111,[.raw 2 0x15f7fd5 8 0x136020c04013102]⟩,⟨2,0x46c155ad81de1f8001a,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020131020c04]⟩,⟨2,0x38dc5c1b73d1f3cb59d4,0x1001010111021,[.raw 2 0x1f7757d 30 0x4b39052f502c02290a241422041d381a081902180210020d01a019012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11382.length) := [(0x1137d67c685706aefaf4,4,15),(0xc8cc4ba9b7920a4b18,13,13),(0x943db1477c424f9f1a0c,13,26),(0xe7257d24d1fc92c3f04,13,29),(0xaf6b2ad4c61602d9de0,13,33),(0xdd7e6c7cb90dfea2a60,14,24),(0x80f70ea5e7e9b7f65e2c,14,54),(0x76fe26ecdff57c4fb1d8,14,56),(0x148de583d26a7a94267ee,14,57),(0x3f9a9a29f2c28ec49198,15,15),(0xd7ad4b2bfcb2c08bde5c,15,29),(0xcea11d0ac0cc09131aa4,15,34),(0x94e4ce56a5ea93a6b770,15,51),(0x1ad3a644bfe1dd9ba3e0,15,52),(0x1522828102dc81502fc2e,15,54),(0x68b2ae4c92991014ad00,15,55),(0x2ed08a8174a4ade135c6,16,52),(0x6e38cedb4e87536ddd70,17,26),(0x57ba5e51ea5064a5c9d4,17,29),(0x2303ac3c6e4522300dce,17,44),(0x7d7fa0eb074cfcdc017a,17,54),(0x30325d7beb052de9e338,17,56),(0x5495274a6678aaec8a4,19,24),(0x13d595fedc0397e6f9b42,21,45),(0x450c4ebccc31fcc38fe6,22,52),(0xf04732320268a722fd7c,22,54),(0xbc151216e3113884ca2,22,57),(0x47191493e9fb9e14f17c,24,24),(0x5cde58bc32f3ac45eb4,24,29),(0xccd3d6a45445f78a5694,24,34),(0x5adb750ba665e71986c,24,42),(0x101f1108bba5bfd23098,24,52),(0x3587eaa11f62eb74a688,24,56),(0x6f87e5fadb95e10ed674,25,29),(0x66c101d0233fbbf8dcc8,25,32),(0x3d0f560e317cc4f2bfbec,25,35),(0x2a3b330f6ca6f6f355640,25,44),(0x3dc8a272885cec50b4e,25,45),(0x114a7f43a5a7b1e846220,25,51),(0x29595c00ecfccf5748a54,26,34),(0x5469e415ab4f6432445e,26,45),(0x388c985347b25a9ce500,26,54),(0xae37d71b6b98f967008,27,34),(0x129f5aedafb9d523a227c,27,45),(0x1d269b88669d612852c02,29,45),(0x24e145c1d2430a6b8992,29,46),(0x27370cab17d58ac87d77a,29,52),(0x10d7f7d604fb97509a224,29,56),(0x14971349cd98cc54a8e46,29,57),(0xbbe1ba5d1cbff166c208,30,35),(0x16007a86d8b003658e450,31,34),(0x76846586b9f5b164e75c,31,44),(0x21a7d676c1877c247b7a,31,51),(0x5a8e45e12d2211ddd180,32,36),(0xa6a83441aa6c7d2693ec,32,44),(0x7aebec019d2c2087d2d0,32,55),(0x314cda99a65fa174faeac,32,57),(0x155dbcdaac438aea32a2c,33,35),(0x19425656000817e94a810,33,44),(0x706e933d3d33c94e3470,33,45),(0x44f756b850cbd0bfe0c2,34,38),(0x24ce35555894ed3f66c,34,42),(0xdd1e2d8004e343665ed4,36,55),(0xb51c350a8434d27f34f,38,44),(0xe306e78a0d0d5330c13,38,45),(0x1a7621a191e72714acf3,38,51),(0xb8d2fc0d1c4860f55c5,40,51),(0x2930f69a41cfc2152791,40,53),(0x53e9a38fb282c8c0d28,40,55),(0x2987668505dec17a0d27,41,55),(0x5f8cf06a9b2629f6473,42,52),(0x2a8ade221f9f0f17141,42,53),(0xfc760c099e26a8f1ce80,44,46),(0x180b9cd3666d2e97cbecb,44,55),(0x15b2874de5dd596daaffb,44,57),(0x503bce415fe2455b5b67,47,51),(0x2ef8b97023b27e637969,51,56),(0x108fca61c59153c421da5,52,52),(0x25bb490860e94ab5ebc95,53,53),(0x48553b8f462f3b79f39c,53,55),(0x2ec7b2d684c77d51f6e6,55,55),(0xf4b007ceaf0e5a86d5ec,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11382

namespace W113Vega13.C00.N11383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x21f9eb1a135b620be91e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x7697e1d6e851b2cbef0e,0x120100111100,[.raw 2 0x37df55f 8 0x138020b04012b02]⟩,⟨2,0x79f19f096ad5b45550ce,0x21011000011,[.raw 2 0x3f75ff5 10 0x135020138020c020b06]⟩,⟨2,0xc51af51b1ad554789bc0,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020131020c04]⟩,⟨2,0xf2590cddc11d0f9d192,0x1110010002111,[.raw 2 0x15f7fd5 8 0x136020c04013102]⟩,⟨2,0x7c8db5ba4c6b8db1ea3a,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x2963ea232380d8b3ce98,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02193605351e33052f01290a240c180a173c11]⟩,⟨2,0x27d656f0a6bf6b569aa2,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020b04]⟩,⟨2,0x30c3581eb7fb91a75544,0x20100111100,[.raw 2 0x3fdf55f 23 0x138020f320a2c052b1e240a230a2206120a0e040d2813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11383.length) := [(0x2f8bdd758589cab21870,12,17),(0x4766a90fb0d99e8adfd8,13,16),(0x36d14630847cf630b274,13,19),(0x12a5b57a50a0b8d0f2b4,13,24),(0x4b0236b10f5f36a8f820,13,25),(0x3e563ffde795611508b4,13,33),(0x36072acddd209ceddfe4,13,36),(0x5f318665bc1526f20ab6,13,48),(0x2bbe75741e3a5df13c66,13,49),(0x5eb1cf2f71264cb7ab4,14,19),(0x11c598994603e37b4900,14,24),(0x230fd39ed3dd4779365e4,14,36),(0x29ebfc9f359fa42a708,14,42),(0x1d7d8cf92fb669c628028,14,44),(0x7eb1740de64725753a46,14,50),(0xc7f862987f3a40f0d88,15,25),(0x17c092501d52133288d0,15,26),(0xfa53050eeb5958eaac28,15,45),(0x178982caf9da29c18a6f8,15,56),(0x905761af78973e948f30,16,52),(0xfd3f0af768538592e426,16,55),(0xe010cb8e708296e9c2ec,16,56),(0x7130bfe3db6979647874,17,17),(0x470fb9d8b7ba4e44867c,17,35),(0x923df3b0582b6b44b4f8,17,50),(0x18fe8a7c380786ad9b00,18,18),(0x1c0c72d015db5a919464,19,35),(0x9051d7ac0fa9a0ae7512,19,55),(0xdab628bc743479a47ebc,21,50),(0x4a7cb9a98ec59b9284c4,22,24),(0x11c613c40048f712c16b8,22,45),(0x224900d1d2d0bac983ee,22,50),(0x69ded837d44b0061e1d0,23,44),(0x9650e5f7891973747478,23,51),(0x88ad71ebece98c0ae348,24,24),(0x1194a94de71c67f031c,24,40),(0x56944a91030c7349320,24,41),(0x24aec72be9d9c7b544be,24,44),(0x18183375f7292777aac88,24,53),(0x1124350b1f25a0a4c766,24,55),(0x53af61a5d0ab38dffc5a,24,56),(0x5e9f81fefca770566b0,25,34),(0x475148ad681532d84242,25,47),(0x1867b6ecd5a25ae27bb96,25,56),(0x3ff9329003c4760e5ad14,26,34),(0x9918227b80ff4c001bb4,26,45),(0x2b4202dd0fff2396ad64,26,50),(0x20e9bd90148271596f716,26,54),(0x5de2a66f5698bd21716,27,44),(0xd54a0771e11c89e720,28,50),(0x434b3abd0d3a34f09a4,29,29),(0x4d98f13989683ba59716,29,45),(0x82b347958e4efbc94442,29,50),(0x1b7c3c015489b396c38a,29,54),(0x1c321f44516042a843a,30,56),(0x1609bd49be8bff8fff8d4,31,34),(0x772ed6ef1ff9e9077f0,31,51),(0xb5373fd2ded84816e910,32,49),(0x68837f4dd9b15c330c7a,32,56),(0x78ca85362f51721998fc,33,34),(0xe2a0391ff955fed158ce,33,50),(0x5bd148ee5bc69c7aecde,33,52),(0x20ab1f3c9dbc6b1a4a004,33,54),(0x159fdbbe864871f61d84,33,56),(0xe821b38675a0baf8fa6,35,39),(0x2bfef1bebc4a459bd076,36,38),(0x1e2fb11b2712e1b2078e,36,40),(0x6daaaceb8afe06d23b7,38,44),(0xdf54f268ecaa4c6aafe,38,50),(0xe5bfe0556ccbfc255ec,38,51),(0x20f0ad57a8ce67d7a62d,40,44),(0xdeeb305a714d50c4d88,40,51),(0x1455d344f1bff2f778,41,45),(0x30f2b5d549780425ebac,41,52),(0xce8c245b14e2da52e57,41,54),(0x113b3552c33176f9bc4b,42,45),(0x1525bc0506d61400a0b8,42,52),(0x15aee9632b76598a945c,42,53),(0x1163708ffd59e93e5a20,42,54),(0x125d3309fb42084c566f6,44,46),(0x28a3811a80e08226314e0,46,51),(0x40eeacf3b2b55b57a23e2,48,56),(0x2180fd990d8fb86bd4efa,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11383

namespace W113Vega13.C00.N11385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x78bf5e3bb3d68b4,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02193605351e33052f01290a240c180a173c11]⟩,⟨2,0x4e2d57d2b651f2a0,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d020a3705300f2c0221061a08190210020f1e11]⟩,⟨2,0x44d45b762c5d1274,0x12011000011,[.raw 2 0x3df5ff5 25 0x1350205380f3705360534052d0a2204180411020e280c1915]⟩,⟨2,0x4d8de61f37493a14,0x1012011000011,[.raw 2 0x1df5ff5 25 0x12b020a3828370a360f340f2d0a230a1802150411040e3215]⟩,⟨2,0x14468c629b15d328,0x11011000012,[.raw 2 0x3d75ff7 8 0x135020134020c04]⟩,⟨2,0x7ce64ffd53895f4,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x33bfa19d3e7f68c,0x1001010111021,[.raw 2 0x1f7757d 21 0xa3705300f2c0221061a08190210020f1e11012d02]⟩,⟨2,0x2842f1b525501d88,0x110010001121,[.raw 2 0x35f7f5d 21 0x13602053705330f2d052c0220061902180a0c0a11]⟩,⟨2,0x9b85b86ab3fe2c,0x1001210111001,[.raw 2 0x1f7757d 21 0x193605351e33052f01290a240c180a173c11012d02]⟩,⟨2,0x260475385c33a908,0x1102100111100,[.raw 2 0x17df55f 25 0x5380f3705360534052d0a2204180411020e280c1915013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11385.length) := [(0x8ebb57c905fd4470,12,14),(0xdedc6bcf1bdca110,12,17),(0x48fbe18ca9879568,12,24),(0x1fc3d4347f15dcef8,12,25),(0x4a9a5c9ecff1b75b0,12,26),(0x87e34b37c0ed888,12,42),(0x72042fd15dfbfc0,13,24),(0x3359a49e42d4140,13,32),(0x2866fe409397a8,13,38),(0x1246fe6e3aca1c4,13,40),(0x256dc3465a7c848,13,49),(0x2d90d8e456fea7f0,13,50),(0x2853498df8d62cf2,13,54),(0xfbb36af24aa71a,13,55),(0x640c0db353fc53d0,14,52),(0x57d94b0b600b67a0,14,55),(0xcb2289aeef6dc5c0,15,36),(0x222e135d05c198bc,15,45),(0x2cc1db38e4a0da48,15,53),(0x932d1eea835d6720,15,54),(0x4267ce0702497574,15,56),(0x28ea16c86874a630,16,45),(0x9d2a85bbf658c7bc,17,45),(0xe55187da2a2210f0,17,52),(0x12c46995b108fe940,17,55),(0x344f7ad406b18b80,19,52),(0x52c5143399d330a8,23,35),(0xeb59b8dcd5951ae,23,56),(0x3a5f673f39cd0d10,24,24),(0x19502a1a87aa1c220,24,34),(0x4c98944cfc9e1570,24,45),(0x79b0da496c85b4d8,24,52),(0x1d76b40ec04deff6,24,54),(0x3f4fbac2a24a6b96,24,55),(0x14ec57f5c8fa4d5f0,25,34),(0xdc9ea5ca9a6a5fc8,25,35),(0x100310efb06a03e34,25,55),(0x148bc8600278d4e70,25,56),(0x487896a6208afaac,26,45),(0x1740e7cd95f008b4,26,52),(0x136f538d2edfb6514,26,54),(0xbc93f13d9520bd6c,26,55),(0x1a16887d9cc16330,29,32),(0x83d4fc918335b690,29,36),(0x3fcb003a6b753f4,29,40),(0xf54f70b2cefb360,29,46),(0x11898cdfe0692e80,29,54),(0x13e714c5b55ea9fe,30,56),(0x3650e5185a0009ae,31,56),(0x2293bcdc4819ef320,32,35),(0x101280e122a7f3e00,32,36),(0xdba62654e0571740,32,44),(0x4b01accb2a0b3dc8,32,48),(0x31ed1f6f1a37d9cc,32,56),(0x14209844382403f8,33,35),(0xe0b7322fe7fc0c88,33,45),(0x49f2a0401dcaae24,33,54),(0x9c1c0240cfba822,33,56),(0xca1847a5ac922670,34,34),(0x7c7e94dbaacb1a310,34,36),(0x5cdb89b5374732a28,34,46),(0x3c27601be46c8f180,34,53),(0x86ec65368b43e14,35,40),(0x322688a9a23379404,35,44),(0x92f2601fcc3a4950,35,49),(0x408b4eb2bc6eb110,36,40),(0x1b42809fa7af42930,36,56),(0x12a7099ae603a7f2,40,44),(0x4ce7a7ab7c8c448,40,56),(0x7719e225f6886f,41,56),(0x101a0b2a4fd78850,42,45),(0x2073443ed0bf5d7e,43,56),(0xb18ef2ad73b9e728,44,46),(0x9440b87574de4e38,44,53),(0x5bafd52ada1988,45,52),(0x1169386c2e2d3c954,46,51),(0x2094b19aaf5f4a6e,52,54),(0x106b1ae883d903aa8,52,55),(0x19296dccc666d4ac7,53,56),(0x119a352b61c5760ab,54,55),(0x4445eebd1107e2b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11385

namespace W113Vega13.C00.N11386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x16be9e51bf9dcb8ad2,0x11021000011,[.raw 2 0x3d7dff5 25 0x135020f3805340a2e052d021a04180211020f0a0c1e041915]⟩,⟨2,0x13f857a96c7dc9c0c6,0x12011000011,[.raw 2 0x3df5ff5 10 0x135020137020c020206]⟩,⟨2,0x10c4fc4b9dd49f1a3a,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d020a3705300f2c0221061a08190210020f1e11]⟩,⟨2,0x137ef9c96316a3eab2,0x110201000111,[.raw 2 0x35fdfd5 23 0x134012d012b0605380531052c021d02190418020f0f0f]⟩,⟨2,0xd4a88be07819e46f2,0x1100120111100,[.raw 2 0x17df55f 25 0xf3805340a2e052d021a04180211020f0a0c1e041915013502]⟩,⟨2,0x2c45cf5f10782df8a,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e0205380531052c021d02190418020f0f0f]⟩,⟨2,0x44a99628340d192a0,0x1001210111001,[.raw 2 0x1f7757d 34 0x193802f7363235193403a9330e29012832240a1901aa18018c170a0d06b919012d02]⟩,⟨2,0x764493b7ddd3d697a,0x1001210111000,[.raw 2 0x1f7757f 23 0x5380531052c021d02190418020f0f0f0134012d012b06]⟩,⟨2,0xcdb64f07fca9030c,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020131020c04]⟩,⟨2,0x2d6f88fe8d0e45c42,0x110010001121,[.raw 2 0x35f7f5d 21 0x13602053705330f2d052c0220061902180a0c0a11]⟩,⟨2,0x19b6f776a4e78c7b6,0x1110010002111,[.raw 2 0x15f7fd5 8 0x136020c04013102]⟩,⟨2,0xe517ff2b58aa851b6,0x1001010111021,[.raw 2 0x1f7757d 21 0xa3705300f2c0221061a08190210020f1e11012d02]⟩,⟨2,0x2f377541e6d4bb88a,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x4881dadba626f0bcc,0x1100120101100,[.raw 2 0x17df75f 10 0x1380202040135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11386.length) := [(0xffb525060b531ea34,12,15),(0x3a594ec024b269c0c,12,20),(0x263097b91e678cc5bc,12,22),(0xa18cb2fc38bde07b20,12,26),(0x4181eea40a72acca38,12,29),(0x9f8479abde2547c8fc,12,33),(0x3612042dca09bfb6a,12,41),(0x66ffdd86634b1f37c,13,13),(0xfadd68eeb233471f0,13,17),(0x9f917f3b3e88d1688,13,26),(0x11583060c87a9abb08,13,52),(0x155c26886bd94e7e84,14,24),(0x116e482be1ad30109c,14,25),(0x13bff3932dcf4723ac,14,52),(0x598db7e7356203fc,14,54),(0x20cfe3ff55161b78aa,14,56),(0x541766cab5d16298c,15,15),(0x13edeb713fd71da888,15,34),(0x354b01b62460f3cc0,15,44),(0x249581f3c80b4c5024,15,51),(0x2cbdc6da511637b66,15,54),(0x1f458dde612973cbc4,16,54),(0x3df9391e7f6a217c08,17,55),(0x44415ca6655787326,19,45),(0x1e219ab08eb249796c,20,35),(0x85967f6e95cae3638,22,35),(0x5264f9dcc2dd67056,22,54),(0xa25967feb3e1bfcaa,23,51),(0x14f5d46e167a3fde18,24,24),(0xac6d3cac83a353faa0,24,34),(0x666ff54d53a187786,24,52),(0x2d8706354d05378754,24,55),(0x151011ffb12148bcc4,24,56),(0xaef3767f34b60c058,25,29),(0x2a60723befb71134b4,25,32),(0xd75dde9d45f8b93e18,25,35),(0x69e6f8f120d72d5dba,25,44),(0xe015518ae35032482,25,45),(0x4f13cc52c21b6d761c,25,51),(0x1b8c9e7fe7092d5ada,25,55),(0x78b733edb50be6c84,26,26),(0x5c6237e9b4ead6f7c,26,34),(0x153cfac09b5f44e2b2,26,45),(0x19407d7a959ef26dc4,26,54),(0x21e0be013f63fd2410,27,45),(0x6f36ca7e32b10f310,29,32),(0x88307b092305c8ad6,29,45),(0x302749af92a4b3edcc,29,46),(0x426e990eee9987fae2,29,52),(0x21f331c7d978305f60,30,35),(0x1d93889069093c9ea4,32,32),(0x8b1488392eea085b04,32,36),(0x818098913362991ee0,32,44),(0x2fbe4bb4a2660ab9e,32,48),(0x689e29a9508ea1d070,33,35),(0x187a082312626d46d8,33,44),(0x22c8331ba860cce9f2,33,45),(0xf2c7c669e7efa61b8,33,55),(0x14493355886fa5fcba6,34,46),(0x5d86e90ffc48c6366,35,38),(0x2f3657d6eae004f90,35,40),(0x548cec2c51b9bbc38,36,40),(0x29aa976f618fb2327c,36,51),(0x1c1b4337c3f420a80,38,56),(0x5e770442bdcae602e,40,44),(0x11acc3e820d823650,40,53),(0x6aaa3a7d314409b8,40,56),(0x464ab93d90cacfcaf,42,45),(0x4bff5782d5585ddfb,43,43),(0x92e924cb5060ab651d,43,53),(0xc879e08185eadb96,44,44),(0x80e68039f3338daa20,46,51),(0x108012f93443fdf45d,47,54),(0xb3754a0047b4fa338,51,56),(0x1c46850f9c8ef5b127,52,52),(0x6bb320c7844b8bd9af,52,55),(0x1d0f1f4165270f145a,53,53),(0x63d760f88e0c7e95c6,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11386

namespace W113Vega13.C00.N11388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,52455,0x100102111100,[.raw 2 0x37df55f 8 0x137020204012b02]⟩,⟨2,69086,0x1100102111100,[.raw 2 0x17df55f 10 0x137020c020206013502]⟩,⟨2,0x46f77,0x11012000011,[.raw 2 0x3d77ff5 10 0x135020137020c020206]⟩,⟨2,89343,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d02053519340533052f192c01290a240c180a173c13]⟩,⟨2,0x3e5c3,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d024b37052f502c02290a241422041d381a081902180210020d01a019]⟩,⟨2,0x2bf31,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020137020204]⟩,⟨2,62993,0x1001210111000,[.raw 2 0x1f7757f 40 0x1c83732363232192f01e12c0429012801962464220a1d0a1901b4180a0d03db1b0134012d012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11388.length) := [(26569,0,0),(53349,0,1),(53294,0,2),(53235,0,3),(53180,0,4),(53165,0,5),(53204,0,6),(53160,0,7),(53161,0,8),(53263,0,9),(53173,0,10),(53201,0,11),(53229,0,12),(26631,1,1),(53215,1,2),(53180,1,3),(53181,1,4),(53228,1,5),(53163,1,6),(53257,1,7),(53160,1,8),(53116,1,9),(53274,1,10),(53110,1,11),(53198,1,12),(26615,2,2),(53195,2,3),(53224,2,4),(53253,2,5),(53220,2,6),(53252,2,7),(53191,2,8),(53166,2,9),(53240,2,10),(53200,2,11),(53207,2,12),(0x35af08,2,34),(0xc721c,2,45),(0x39cbe6,2,52),(26574,3,3),(53205,3,4),(53218,3,5),(53241,3,6),(53286,3,7),(53235,3,8),(53159,3,9),(53287,3,10),(53205,3,11),(53201,3,12),(26612,4,4),(53239,4,5),(53229,4,6),(53237,4,7),(53238,4,8),(53192,4,9),(53265,4,10),(53209,4,11),(53218,4,12),(0x3d8913,4,35),(0x1ce9c2,4,44),(26607,5,5),(53248,5,6),(53224,5,7),(53212,5,8),(53255,5,9),(53215,5,10),(53249,5,11),(53237,5,12),(26604,6,6),(53223,6,7),(53264,6,8),(53182,6,9),(53214,6,10),(53216,6,11),(53206,6,12),(26577,7,7),(53204,7,8),(53293,7,9),(53104,7,10),(53274,7,11),(53263,7,12),(26641,8,8),(53265,8,9),(53226,8,10),(53290,8,11),(53215,8,12),(26577,9,9),(53283,9,10),(53171,9,11),(53190,9,12),(26569,10,10),(53252,10,11),(53229,10,12),(0x10006e,10,36),(26606,11,11),(53199,11,12),(0x425a6a,12,12),(0x3aa23a,12,35),(0x1a0204,12,44),(0x379285,12,45),(0x1e1e69,12,51),(0xa3329,12,52),(0x2ffb6,12,55),(41180,13,13),(16245,13,14),(8551,13,15),(0x1b2a8,13,24),(70835,13,32),(0x565be,13,46),(45866,14,24),(0x3ac00,14,25),(58426,14,26),(0x1eed3,14,29),(0x1e637,14,45),(0x1ae14,14,50),(0x5e829,14,55),(0x32f56,15,36),(0x8dd71,15,44),(12990,15,45),(0x3cf53,16,45),(0x2164e,17,44),(0x25059,17,45),(0x549bd,17,52),(6121,20,52),(0x1b2e1,21,52),(78236,22,52),(0x10d557,24,34),(10395,24,40),(0x6317b,24,50),(0x20747,25,29),(0x2f5fc,25,32),(0x1d30e,25,44),(0x7d049,26,34),(0x30cab,26,35),(242,26,40),(0x533b5,26,44),(0x1daa8,26,51),(0x31f66,26,54),(0x11d388,29,36),(53084,29,46),(78783,29,47),(0x2d78c,29,50),(0x49ae0,29,52),(0x7fc50,29,55),(20250,30,44),(73879,31,45),(0x112c49,32,36),(92094,32,44),(0xdbe45,32,45),(49341,32,50),(0x80055,32,52),(0x65e86,32,55),(23769,33,45),(0x50da1,33,50),(0x61df1,33,52),(0x24845f,34,35),(0xc2a07,34,36),(0x4d4b9b,34,46),(0x11d6e3,35,44),(0x4e0aa6,35,55),(0x2b78cc,36,53),(17421,38,44),(29788,38,52),(741,40,50),(0x2841bc,44,46),(0x14f8c8,44,48),(16176,45,45),(0x6e6be,45,52),(0x39b86,46,46),(0x1674f7,50,53),(0x121d24,51,55),(0x1914b,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(790,![26,-39,-19,-28,-12,10,-3,34,16,-40,38,-19,-16]),(56941,![1,-2,0,-2,-4,-2,-1,3,3,4,-4,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t11388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11388

namespace W113Vega13.C00.N11390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x36fe06a83556a0,0x110201000011,[.raw 2 0x35fdff5 24 0x138022404012a01290128012701261421141a461801af11]⟩,⟨2,0x12ef300d199588,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d02053519340533052f192c01290a240c180a173c13]⟩,⟨2,0x18f4e23a7e8148,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x67a1fe3a0f156,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,0x1792b0fa338c92,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x4fbc1178257c,0x110210001111,[.raw 2 0x35f7f55 23 0xa3714340f320a2c14240221041f021802101913013602]⟩,⟨2,0x6b31564aa814c,0x1012010001111,[.raw 2 0x1df7f55 12 0x13702030401360134013206]⟩,⟨2,0x332c5c141d78,0x1210111100,[.raw 2 0x3f7755f 35 0x2335233419320531052d0a240a2202210620021e021d061a2018411b01380224020c06]⟩,⟨2,0x2f5048424f88ce,0x112001000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x1848e78bcb5062,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110138022404]⟩,⟨2,0xc8df0f833a158,0x121001000011,[.raw 2 0x377dff5 19 0x138020537052c0a24042002190218020f0a0f]⟩,⟨2,0x21f9a570c05e42,0x11011000012,[.raw 2 0x3d75ff7 8 0x135020134020c04]⟩,⟨2,0x8f3b6ec6acefe,0x1020110111100,[.raw 2 0x1fd755f 19 0x537052c0a24042002190218020f0a0f013802]⟩,⟨2,0xa946fd03b2100,0x1021010111100,[.raw 2 0x1f7755f 19 0x537052c0a2304200418020d0a0d0138022404]⟩,⟨2,0x195ce6a94a99aa,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11390.length) := [(0x105694813b99d56,2,50),(0x1a35cc80bed0b0,3,17),(0x4a983912fd1280,12,15),(0x6ec720fab4c854,12,16),(0xcdfcbf1c849db4,12,17),(0x1adbc64bc31934,12,19),(0x15e76327be683f8,12,26),(0x3e9ef2607d28a0,13,33),(0xa4e6c07cb53600,13,35),(0x15e6c544d395cc,13,36),(0x1da82a6b3ddb5e,13,51),(0x48daf7d882c8a2,13,54),(0x4bdac7ad4aa150,14,36),(0x6f5d529b22d98,14,44),(0x19bb19ebe7d68a,14,47),(0x6443176a6936a,15,46),(0x18eac5758bb6c,15,54),(0x14f7080a075fa8,15,55),(0x58efab2b22448,16,33),(0x8d2e6cf3ef1df4,16,46),(0x78991c3a5d33c,17,47),(0x15171607ab269e,17,50),(0x49cd7da0622e4e,19,56),(0xe193c8b9821ebc,21,36),(0xd2a7459a587d2,21,47),(0x3dcb805589a54c,22,35),(0x254175c2689158,23,44),(0x20d5b8139ae708,24,24),(0x25a8734efa9c06,25,44),(0x3b432a9e9ac274,25,56),(0xa61b50fabc2bc4,26,35),(0x6443176a6936a,26,50),(0x93a5fb7d81120,29,36),(0x5c6360c07ec710,29,48),(0x1aed75bf9aa0b4,29,56),(0x292b532eb524a0,30,35),(0x12a488461a272a,31,56),(0x5b9cb8990afbf0,32,35),(0x113e3f707f1008,32,36),(0x35ce7f9dcd0a02,32,44),(0x5867becad9583e,32,48),(0xb821f9a2bb684,33,33),(0x1fbd846a5e449c4,33,35),(0x15fe2723c749838,33,36),(0xb63ea6050907a4,33,44),(0x10355c58d3bc0d4,33,45),(0x44977b496591a4,33,47),(0x49314fb4f7700,33,50),(0x3887e2a05641c,33,52),(0x5b93ec647ef0a,33,56),(0x4ed6d96123cc96,34,46),(0x16b15febda818e,35,39),(0x7730f3cf81e62,35,40),(0x172707a0ffb91e,35,41),(0x17a379ead77e76,36,40),(0x3194d4e30f0c3e,36,55),(0x87a9bbdbb9b4f,40,44),(0x3a1b85a47fa8b2,43,44),(0x42eb2c6a7ddd49,43,47),(0x55b51778fd521f,44,46),(0x5517f354b10fd,44,53),(0x50fcad6a2b9ec1,45,45),(0x54443572d9f027,46,46),(0xb4995c7e668004,46,47),(0x1a9ca817629b1a3,46,55),(0x366241c78e771c,47,55),(0x80adfbc4755262,48,48),(0x111da262c6ab46,48,49),(0x3a665c54ce74a2,48,56),(0x3eec92c324a41a,49,50),(0xb5d3e13666b1b4,50,55),(0x568d531789bb1c,50,56),(0x1b032f751edc01,52,52),(0x4cb6ceafdaa963,54,54),(0x81043c3b3b1c97,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11390

namespace W113Vega13.C00.N11391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1cae6e88b9097709e,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d02053519340533052f192c01290a240c180a173c13]⟩,⟨2,0x5b6c8d7ee6ea79f8a,0x11021000011,[.raw 2 0x3d7dff5 8 0x135020138020b04]⟩,⟨2,0xefdec4b4cbb662a8,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,0x9e48590b7473fc7e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x147de05298aa19f36,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201380133013206]⟩,⟨2,0x639861b6cfa69284,0x110210001111,[.raw 2 0x35f7f55 25 0xa380a3719340f32052d0f2c0a24061f021d02101e15013602]⟩,⟨2,0x180001185ff725c44,0x1012010001111,[.raw 2 0x1df7f55 12 0x13702030401360134013206]⟩,⟨2,0x5019d735d7990472,0x1001210111001,[.raw 2 0x1f7757d 23 0x53519340533052f192c01290a240c180a173c13012d02]⟩,⟨2,0x16c8dbd7e36d945a6,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020131020b04]⟩,⟨2,0x23661b6b29809e12c,0x1000120111100,[.raw 2 0x1fdf55f 25 0x1380214350a3419320a30052f052c0a240a22021d080e2d15]⟩,⟨2,0x24648812052fe2fae,0x1000210111100,[.raw 2 0x1ff755f 27 0x138020a370f350a340a330f32192d052c0a240a22021d08121e17]⟩,⟨2,0x14fb5580e010658e,0x111021000011,[.raw 2 0x357dff5 25 0x14350a3419320a30052f052c0a240a22021d080e2d15013802]⟩,⟨2,0x310730f3cf5250b8,0x111201000011,[.raw 2 0x357dff5 27 0xa370f350a340a330f32192d052c0a240a22021d08121e17013802]⟩,⟨2,0x50e44e6277481b3a4,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11391.length) := [(0xaeb89e278136a36f8,12,13),(0xf2f48b4a938d9de5c,12,26),(0x33762ee40a3b20d0,13,13),(0x9af56f9c4e4b9df0,13,25),(0x3883fac423370abfc,13,33),(0x1192498150111b2770,13,35),(0x2b6e3789c26947564,13,36),(0x105afefc368758984,13,51),(0xab0d9d81fd8c98bb8,14,34),(0x7076baa0c49c02b86,14,44),(0x1778880a97c82a814,14,45),(0x7871aa697142cb28,15,26),(0x96ee61e403a3cabd0,15,52),(0xc719f14888ae516b0,15,56),(0x10280bf34e5661648,16,26),(0x4552a5f6a630a686e,16,46),(0x18de50e65375e6086,16,52),(0x7668b3d6c3a957996,16,55),(0x2077580570229656e,17,45),(0xc88b4b7e55dfd8862,17,50),(0x526b8593b8d27f0c8,17,52),(0x21413cd171340f43c,18,18),(0x1d47b723a22e7f02,18,48),(0x207335924518bd5f2,19,52),(0x4e40b75452eee34a,21,44),(0x5fdeb632b386fcdf8,23,44),(0x19e2ff7e35e7da77c,24,24),(0x928ec7f583361c514,24,45),(0xa8811fa62e7e43796,24,52),(0x13869d816be277d10,25,35),(0x234aacf459f523b28,25,44),(0x38864e6d8ff303518,25,54),(0x853e260385b25e388,26,34),(0x3022428ae8020af78,26,35),(0x84d36387521d8bdc8,26,44),(0x99e49d5799a3e230,26,47),(0x104906671af611c06,26,52),(0x41a1144bb06afeda,27,45),(0x45fd150a5f855525c,27,52),(0x91cfcefa500dcde8,29,33),(0x822f1e5d0a955b8e8,29,36),(0x336444493e52f900a,29,52),(0xa583faca9b4117504,30,35),(0x4b1c9155e095caebc,31,44),(0x1baa63312030e907a,31,45),(0x7871aa697142cb28,32,32),(0xe9428eef88cf269c8,32,35),(0x27997a097128a710c4,32,36),(0xab6d124c993d564e8,32,44),(0x125cfcda5691599d4,33,33),(0x20ec4404eac39deb2c,33,35),(0x33380ecf89d536bfc,33,36),(0x89bfc9fbbf22da930,33,44),(0xbfb507e6018784594,33,45),(0x3af08c9b4fc4b3dc8,34,46),(0x14a29d9debb0f8f18,35,39),(0x156be24d4586b0f7e,35,41),(0x39a50b72c42b75c4,36,38),(0x212dbf2c84eaf5340,36,40),(0xd3f9a1195f203d0b0,36,55),(0x1b216942f5c7e4ec6,38,44),(0x1318c7c47240f1cb,38,45),(0x1fc96d65b3b2d51f,38,52),(0x402d84f0a5586a5,40,48),(0x76d12974aac99beb,40,53),(0xba3f627d0d4dfa8a,42,46),(0x13517451edb73052,42,52),(0x13f151d1ade8a96f9b,44,46),(0x1638358291afbc38d2,44,56),(0x6ef934c52b886caf0,46,50),(0x723d03c8cbd0c1a76,47,52),(0x3449a0fef1fe0258b,48,49),(0x9657f990093993408,48,51),(0x14318eebbe3542171b,48,53),(0x2cc49bca808dd6bdb,48,54),(0x119d8d36fa5506878c,53,53),(0xa5e78e6e13b2084a8,54,54),(0xe0aa9341af8f0d4e0,55,56)]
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
theorem conclusion : AffineWireTree.Solves t11391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11391

namespace W113Vega13.C00.N11394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x66afdbb5cb60f4d390,0x110201000111,[.raw 2 0x35fdfd5 29 0x133012e012d06053505330a320531052f052c14240a22021908181915]⟩,⟨2,0x13966e92f747c4fd7e2,0x110201000110,[.raw 2 0x35fdfd7 32 0x12d024b331430192f232e2d2c0228462432220c1f0a1d041b1419301801aa1b]⟩,⟨2,0x3b833ec05cf85811344,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020a360a3205310a30142c0a240a22021d0a1a0619020f2317]⟩,⟨2,0x1a7a8eaabc8dab508c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x12994406301c5754e40,0x1001210111000,[.raw 2 0x1f7757f 29 0x53505330a320531052f052c14240a220219081819150133012e012d06]⟩,⟨2,0x253afeaf3ca8c6cd438,0x1001010111021,[.raw 2 0x1f7757d 27 0xa360a3205310a30142c0a240a22021d0a1a0619020f2317012d02]⟩,⟨2,0x28d4603af64e613920e,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x1fb6254a6bddeee5d4e,0x211011000011,[.raw 2 0x3d75ff5 10 0x1330132012e06013602]⟩,⟨2,0x156e20a0b401d73851e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360131012e06]⟩,⟨2,0x78ef4d79d9ef7e84b8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360201330132012e06]⟩,⟨2,0x15cbbdb5d629b2ea644,0x110021000111,[.raw 2 0x35fdfd5 25 0x12e02053505330a320531052f052c14240a22021908181915]⟩,⟨2,0x6a86af037f2dbf3c0e,0x110211000010,[.raw 2 0x35f5ff7 10 0x1320224040133020204]⟩,⟨2,0x119f500cacba50438e,0x1011010002011,[.raw 2 0x1d77ff5 10 0x12c0201360131012e06]⟩,⟨2,0x256add12c016f20fa2,0x11011002011,[.raw 2 0x3d75ff5 10 0x131012e012c06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11394.length) := [(0xc321857a49aa620844,4,18),(0x281e0dbb45f4f6a88,13,26),(0x82ef0aabd0333f23044,13,35),(0x3101fe91b745b363b96,13,51),(0x59cdfc2573031ae7f98,14,34),(0x9cf2978294f5ea45c44,15,44),(0x419d335d9075b67d56,15,51),(0x7456c3d2bbbb9852906,16,46),(0x21b9ec026ad5b871c38,17,50),(0x184c09153a303c348fe,17,54),(0x1413f95bf44a1a05dcc,18,29),(0x40f2587352e632e924,19,29),(0x3c54e017cc036a9ba4c,21,34),(0x65a84a0644b83c6ac10,21,36),(0x115a6964668e4c17eba,22,52),(0x1209229dc8b49234824,24,24),(0x6e6a909391b81b610,24,27),(0x31e266d1813122a9260,24,29),(0x1374bdc767df95a8f4f0,24,34),(0x29b6ba860ca4c46a98,24,40),(0x2e467167ecdecd9ac6,24,42),(0x12e72c73f8b63a0b008,25,29),(0x11ecfd5a60e6cbd1b8c,25,32),(0x183b76a27db490083368,25,35),(0xc5f4b498c8e03ef4cd2,25,44),(0x1df3434928c84a75c5a,25,49),(0x565b421df919aa4ab72,25,51),(0x2186ac3c751075cdd8a,25,52),(0x626416d15cd81198234,25,53),(0xc5dbcb2bd7b3945510,26,26),(0x1143f70b62082b75505c,26,35),(0x6bf201ca255a041d080,26,44),(0x25b9e6f99993c3234a,26,47),(0x514c29db59c23c3c230,26,50),(0x18ab690780778f8675c,29,29),(0x1b493717ee9f27a3918,29,33),(0x14a26961136bbd8814,29,42),(0xd124584b6f767169f00,29,46),(0xd8eb59607ccb31ff9e,29,48),(0x345f582cf127b0982b0,29,54),(0x1998e0e99a60b2f8fdc,30,35),(0x4bfeb1da0580254a322,31,44),(0xba1efa41befeebf3b6,31,50),(0x18f5b9689f985d0c81ac,32,34),(0x426b91d1ac35f95674c,32,35),(0x10fe935b028a30aa6094,32,36),(0x1839b51ba5e2375c58,32,40),(0x91f2fa7dbf24b655130,32,44),(0x3c5dac75cd48ad7004c,32,48),(0x4f32e03adf7af01119c,32,49),(0x2509571fd7ea20bbf8,32,52),(0x2a4e72bf192ab2728c6,32,53),(0xd9a15b0a5b736560648,33,35),(0x1abaafca4c0936a6060,33,44),(0x1c0cbf695c2010cefda,33,53),(0x77c392d19f096be4328,33,54),(0x3cc00b2b6a8029b152,34,38),(0x667d89b5716c12fb3c,35,39),(0x124b2485bb2c14c4a646,35,53),(0x173c3b8babba732082,40,44),(0x851275450eca58e0d7,40,46),(0x1cf2fe91c49a835ed3,40,49),(0x734360c26b0287a4e6,44,44),(0xe1bb4d6c9eb0de4eb3,44,46),(0xb8b9ea34d9705674581,44,53),(0xf3922a76903e2439f16,45,45),(0x1b0ee11c4ff6a6d89fa,46,47),(0x3d462dd3567605f5e1e,46,50),(0xb4444bf70212d01f47,47,50),(0xcc9040a120635a7f18,48,53),(0x1470ea747524f114d9c,49,49),(0x34f9890d89d04b5af77,49,50),(0x24d827ce1ddfddda624,49,52),(0x53e0d5e7f996f00b84c,49,53),(0x3383250652ac5cace8f,50,50),(0x2c40942a5b9387e2ada,52,52),(0x505402d16696198ac9e,53,53),(0x1777989efd6026804d79,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11394

namespace W113Vega13.C00.N11395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x629f12928,0x21011000011,[.raw 2 0x3f75ff5 10 0x1360201350222020206]⟩,⟨2,0x64bc8e4c4,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d02053505330a320530052c0a240a22081a02191413]⟩,⟨2,0x420a8099c,0x1001010111021,[.raw 2 0x1f7757d 23 0x53505330a320530052c0a240a22081a02191413012d02]⟩,⟨2,0x4c6bd71c,0x1001210111001,[.raw 2 0x1f7757d 23 0x23363c33232f0129012846240a1f0a1a18187813012d02]⟩,⟨2,0x29259c2e8,0x1001210111000,[.raw 2 0x1f7757f 29 0x53505330a320531052f052c14240a220219081819150133012e012d06]⟩,⟨2,0x2fdcffb70,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020206013602]⟩,⟨2,0x35fa9fb7c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x283a5026c,0x110021000111,[.raw 2 0x35fdfd5 25 0x12e02053505330a320531052f052c14240a22021908181915]⟩,⟨2,0x74e1988,0x1002100111101,[.raw 2 0x1fdf55d 8 0x133020204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11395.length) := [(0x571c50348,0,29),(0x13c08b40d8,2,13),(0x1b9f695b8,2,25),(0x2c8ee7ea54,2,34),(0x3809e52b80,4,47),(0x2a3a5a410,12,15),(0x3f3d4fd18,12,24),(0x1462c421d0,12,53),(0x4a0af5010,13,45),(0x147830628,14,24),(0xea3ae300,14,29),(0x36eb3af30,14,34),(0x4c5fe5b18,14,36),(0x220a2a4f0,14,45),(0xdb0a9d04,14,50),(0xbbc136dbc,15,34),(0x35028c780,15,36),(0x44f761bc,15,45),(0x13827f720,16,53),(0xe6b6295fc,17,34),(0x4d0146818,17,45),(0x5a5013984,17,50),(0xf05c57d0,18,29),(0x2f1077850,19,35),(0x18d001e1c,21,34),(0x24786d1964,22,34),(0x12148c5a2,23,44),(0xb2edb48,24,24),(0x26d1da84f8,24,34),(0xfb0887dee,24,44),(0x2a7c7fe08,24,52),(0x1b645c3300,25,35),(0xcae342f96,25,44),(0x16763e3c80,25,45),(0x51789a7d0,25,47),(0x19a0edfb20,25,51),(0x5ff0d4ea8,26,26),(0x6a9ad7d70,26,34),(0x2ec7ce64b8,26,35),(0x1cc31a9228,26,53),(0x179d29310,29,29),(0x3097eb5b0,29,35),(0x4b9c5c7b4,29,51),(0x79e0ad868,31,44),(0x278c519bc8,32,36),(0x166fb3828,32,44),(0x509c6010c,32,45),(0x5b2cac44,32,50),(0x48feb4838,32,51),(0xc327fe05c,33,34),(0x8be11247c,33,45),(0x2cdf67050,33,47),(0x18631f4e8,33,53),(0x253fb28d88,34,36),(0x3ccfd2f0e4,34,46),(0x6aee99ab2,34,53),(0x3b78f66c70,35,35),(0xbbeb1ab9c,35,44),(0x2779b51d50,35,48),(0xd7c03e3f8,35,49),(0x33da6edc88,35,50),(0xa8d97ed5ec,35,53),(0x79558b942,36,44),(0xde299d8e8,36,46),(0x15bd582e10,36,53),(0x36f0342cf,44,44),(0x33e822c6cd,44,46),(0xb23b04b30,44,48),(0x7b4ad0861,44,52),(0x1925aa80c3,44,53),(0xc3584c574,45,45),(0x29104d926e,45,46),(0x1a586d1880,45,53),(0x42e393280,46,46),(0x1f9aa70a58,46,47),(0xb14f5507c,48,51),(0x9ae7439b8,48,53),(0x138f361512,50,51),(0x273ca6d84a,50,54),(0x2b1ce939c2,51,53),(0x11eaace3dc,51,54),(0x226daf41ca,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t11395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11395

namespace W113Vega13.C00.N11398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2e5a51965c9420f342,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370130012d06]⟩,⟨2,0x89bce6301c9ef28ec,0x1001010111200,[.raw 2 0x1f7757f 10 0x137020133012e012d06]⟩,⟨2,0x3f7c7c8b55b105906,0x1002010111100,[.raw 2 0x1ff755f 32 0x1370201e136323502933304a62d01e12c062a042832235a1d461c0a0e05a317]⟩,⟨2,0x46bb0d3060a2d8c4,0x1001010111021,[.raw 2 0x1f7757d 21 0x13701360133012c02240223020402010211012d02]⟩,⟨2,0x1da4d18fd824bb278,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d02013701360133012c02240223020402010211]⟩,⟨2,0x2cc8aa6dd3bbf31fe,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201370133012e06]⟩,⟨2,0xc7c9b0bf7941b7ede,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x6f1b4ff4bf56e9cb2,0x112101000011,[.raw 2 0x35ddff5 32 0x1e136323502933304a62d01e12c062a042832235a1d461c0a0e05a317013702]⟩,⟨2,0x2f75f5f1e457e1cd2,0x1001210111001,[.raw 2 0x1f7757d 29 0x233623355f33232c0129082801d2240a1f0e1d341a341802a717012d02]⟩,⟨2,0x69ce0f087659144e,0x1011010200110,[.raw 2 0x1d77fd7 19 0x13701350134012d0222020c020a020f013002]⟩,⟨2,0x2796f9d8f1873cdb8,0x1000210111100,[.raw 2 0x1ff755f 34 0x13702240401e136323502933304a62d01e12c062a042832235a1d461c0a0e05a317]⟩,⟨2,0xee768d521a3867874,0x1000120111100,[.raw 2 0x1fdf55f 35 0x13702240401e136323502933202932e642c012a092832235a1d141c32160a0e06b919]⟩,⟨2,0x55439eec7f6242a68,0x110201000111,[.raw 2 0x35fdfd5 16 0x133012e012d06013701330132022408]⟩,⟨2,0x82bc80c5cb23c694c,0x1001012111001,[.raw 2 0x1f7757d 10 0x1370130012b06012d02]⟩,⟨2,0x4215c1f2eaf9981c0,0x111021000011,[.raw 2 0x357dff5 35 0x1e136323502933202932e642c012a092832235a1d141c32160a0e06b9190137022404]⟩,⟨2,0xc8fdb1eb3e49aa7c8,0x111201000011,[.raw 2 0x357dff5 34 0x1e136323502933304a62d01e12c062a042832235a1d461c0a0e05a3170137022404]⟩,⟨2,0x2d8e99f14f576eb8c,0x110101002011,[.raw 2 0x35ddff5 10 0x130012d012c06013702]⟩,⟨2,0x295f6b1074bdd350,0x1010010101120,[.raw 2 0x1df775f 20 0x137012d012c022402230a01360133012d020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11398.length) := [(0x86ca4d3c16b391b7e4,12,13),(0x40b13daa4010882d20,12,14),(0x7b311e054d9110d5d4,12,26),(0x70a5190ae14343205c,13,35),(0x1770757935bf90fa90,13,44),(0x2686e23e67a79c2bc4,13,51),(0x79b73008fa75a6d48c,14,36),(0x125d7b3f6dfeec005e,14,53),(0x58efb51ae27d2d7062,14,54),(0xa8144e16e363d21b4,15,36),(0x1ea02180f7d55146d0,15,44),(0x1aba8c118b23786d26,15,51),(0x14d5b1ce6e51a32936,15,52),(0x2e58ce02cf3cff91ec,17,35),(0x50e22eb194468a32be,17,51),(0x53bae9fa8a5c070a9c,17,54),(0x32a174a14b2853a75c,18,35),(0x7b39fe23a9a8b4748,18,44),(0x3932414d16613360a,19,45),(0x5cec819a57341644,21,34),(0xf6fb9e7849bf64dc6,21,54),(0x38445580ff5e6ceaac,22,36),(0x14ac26dfcfa6380d50,22,54),(0x1baad087f8e1f99b8,23,34),(0x16625af62b565e822e,23,44),(0xb695064e03d67b4d8,23,51),(0x566035d1e7acdf1cc,24,24),(0x13ede9e8c027bd25e8,24,51),(0xf427618ae9cd5b864,25,29),(0x2607907e54310fc488,25,35),(0x54b14ae9cfebc2707c,25,44),(0x11c72711205e8bf756,25,45),(0x66aa004fc6b79aa22,25,47),(0xefe15407ccaeb2e0,26,26),(0x66e9fea4a0fc3ce6c8,26,35),(0x17cf7020ee4027d034,26,51),(0x83d3d2adeb557a8a,26,55),(0x19bdb4cff045943c70,28,35),(0x491598da370d56a5de,29,48),(0x25660622457c480a92,29,54),(0x7c8cf71efab120f62c,30,35),(0x46ca763ca36af23ea2,31,44),(0x8f36fe77aabb3e79c,32,32),(0x1f5489b6715a157c58,32,34),(0xe535eeeebe6db528c,32,36),(0x2690bfc1e8ddb574f4,32,48),(0x607ec6b03c700011a,32,53),(0x111cf1bfd34ff0c430,33,33),(0x248a10f49550fd3bb4,33,34),(0x760729a3ed8390cb60,33,35),(0x81e60bcd78219ee,33,44),(0x652c30c4bff2b5b498,33,45),(0xdf5131ecf160a38e2c,34,46),(0x1cd5a32a2beaea986,35,40),(0xcfa7c71cc4e846cc2,35,54),(0x215b88e552fcd7fc,36,38),(0x19639833e43344cc16,36,40),(0x2597dd41063257ae4,36,42),(0x513af1194018577d,38,53),(0x8cd296554f02ae,40,40),(0x6fb67484f2ed236f4,40,46),(0x1c6a7d0699c84e92d,40,52),(0x1e3d504a7875da79a,40,53),(0x10bc64379f6e47b05,42,45),(0xea0e29892f2dc8d4,42,46),(0x2a1ffbe6b8b693df9,42,53),(0x886475bd71576b62fd,44,46),(0x6fcbf8dfbc487f9685,44,47),(0xe24d1a495261d37fb,44,48),(0x19773128371ddf14d7,45,45),(0x276f798764bfbbe4a3,49,49),(0x22c6330401eb4037e4,49,54),(0x1f4ed2f5c677b4c7b4,52,52),(0x71dd4366735b81bab,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11398

namespace W113Vega13.C00.N11400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2eda2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x39bb5,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,31573,0x110201000110,[.raw 2 0x35fdfd7 32 0x12d0223384636233501cd332330462c04290b280298241a1f441a6018048319]⟩,⟨2,8563,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x43030,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,26688,0x1010120111100,[.raw 2 0x1ddf55f 23 0x538052c052b14240a2304200418020f0a0c0f13013602]⟩,⟨2,0x26742,0x101021000011,[.raw 2 0x377dff5 23 0x136020538052c052b14240a2304200418020f0a0c0f13]⟩,⟨2,72816,0x1011012000010,[.raw 2 0x1d77ff7 8 0x134020130020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11400.length) := [(5270,0,0),(9913,0,1),(10077,0,2),(10402,0,3),(9254,0,4),(8954,0,5),(9279,0,6),(10351,0,7),(8975,0,8),(9728,0,9),(9126,0,10),(10002,0,11),(9959,0,12),(5373,1,1),(10954,1,2),(9665,1,3),(8621,1,4),(9284,1,5),(9236,1,6),(9458,1,7),(9239,1,8),(9047,1,9),(9615,1,10),(10349,1,11),(10758,1,12),(0x289718,1,35),(5976,2,2),(9436,2,3),(8248,2,4),(8999,2,5),(9476,2,6),(9995,2,7),(8948,2,8),(8797,2,9),(8851,2,10),(10887,2,11),(11159,2,12),(0xff94f,2,15),(0x24fe5b,2,34),(0x7ae8d,2,54),(5217,3,3),(9574,3,4),(9313,3,5),(9189,3,6),(9917,3,7),(9304,3,8),(9524,3,9),(9778,3,10),(9714,3,11),(9543,3,12),(5279,4,4),(10041,4,5),(9775,4,6),(9635,4,7),(10042,4,8),(10112,4,9),(9860,4,10),(8710,4,11),(0x7442b,4,12),(0xd49a8,4,44),(0x11fc9e,4,51),(0x129c24,4,55),(5064,5,5),(9519,5,6),(9172,5,7),(10142,5,8),(9667,5,9),(10147,5,10),(8914,5,11),(9748,5,12),(5098,6,6),(9974,6,7),(9545,6,8),(10365,6,9),(8867,6,10),(9563,6,11),(9087,6,12),(5160,7,7),(9171,7,8),(9429,7,9),(8905,7,10),(10249,7,11),(8884,7,12),(5078,8,8),(9670,8,9),(10163,8,10),(8940,8,11),(9744,8,12),(4915,9,9),(9590,9,10),(9844,9,11),(7613,9,12),(5353,10,10),(8694,10,11),(10534,10,12),(5164,11,11),(10610,11,12),(5337,12,12),(18548,12,24),(0x33547,12,26),(0xfd722,12,44),(86666,12,50),(0xfaf65,12,54),(0x3d36d,12,56),(0xfd48b,13,35),(0x1cddc,13,45),(0x30a3a,14,24),(1079,14,26),(8216,14,35),(0x7853e,14,36),(0x28279,14,52),(0x360cb,14,54),(54276,15,24),(20745,15,44),(46360,15,45),(37517,15,53),(60247,15,56),(0x79788,17,52),(0x43b25,18,35),(0x3568a,24,24),(0xb8ce1,24,44),(0x424f1,24,52),(76297,26,32),(0x89e90,26,35),(2662,26,40),(0x4ffb3,26,55),(0x25782,27,35),(0x108b27,31,35),(0x2d534,32,34),(0xb54cc,32,36),(0x1caf1,32,44),(273,32,56),(0x83194,33,35),(0xc8e28,33,55),(13409,34,51),(0xd94b9,34,52),(21942,35,40),(92370,35,42),(0x1925a,35,43),(0x15c321,35,44),(0x63fbd,35,54),(0x501c59,36,44),(0x2c7822,36,45),(3007,40,44),(0x3b0e7,43,54),(0x2fe4eb,44,46),(0x10f7d1,44,52),(0x91949,44,56),(0x269148,45,46),(0x3a2c2,45,54),(0x505fb,45,55),(0xdd0bd,46,54),(0xd62ef,47,51),(70850,47,52),(0x9c7d4,49,55),(0x8f7cb,50,51),(0x98545,50,52),(0xe6d52,51,52),(0x2210fa,51,55),(2542,52,52),(0x8c23f,52,56),(0xe8df3,54,55),(0x2a445,54,56),(0x2b1cb,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26680,![0,0,4,0,-3,-2,1,3,-2,0,-3,4,2]),(903,![3,9,16,-16,-6,7,19,-25,7,-40,15,33,-36]),(22859,![1,2,-1,4,3,-2,4,-4,-2,0,-1,2,2]),(629,![18,9,40,3,-12,-13,-2,27,-13,-20,-23,19,22]),(0x1fcc8,![0,2,-2,1,3,-1,1,-4,-1,2,0,2,2]),(0x1ddba,![0,1,-3,2,0,0,2,-4,0,1,-1,1,1]),(249,![21,10,21,4,-19,-28,23,20,-28,22,-40,35,-31]),(325,![0,36,40,-7,-31,-2,-9,-21,-2,-28,13,25,33]),(1245,![30,5,-11,40,-3,-13,-28,13,-13,6,9,-6,19])]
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
theorem conclusion : AffineWireTree.Solves t11400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11400

namespace W113Vega13.C00.N11403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xdad4222c5fa65d17cbd2,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d02233623355f33232c0129082801d2240a1f0e1d341a341802a717]⟩,⟨2,0x99fc8d1a0887824c9f490,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x1d0ccc555696a521b3722,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xa63b4465ba26890a36048,0x112001000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x1d5a13d462da19435a42c,0x110101010021,[.raw 2 0x35dddfd 21 0x137020404053805360f2d0a2c1423041a06180f0f]⟩,⟨2,0x6e263720628d38834e0c,0x110101010120,[.raw 2 0x35ddddf 32 0x12d02040450381e363735053314310f307d2c0a2446221c1a0e19081001be19]⟩,⟨2,0x9cd8810a5a95b26ef0f6,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x2afb68abb2efce0f0580,0x1001210111001,[.raw 2 0x1f7757d 29 0x233623355f33232c0129082801d2240a1f0e1d341a341802a717012d02]⟩,⟨2,0x1a6a1cdcda9ce68184cfa,0x1001010101120,[.raw 2 0x1f7775f 21 0x53805360f2d0a2c1423041a06180f0f0137020404]⟩,⟨2,0xb939b3cb91015ca5fb04,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x30bbaf54e97d947133220,0x111002000011,[.raw 2 0x357fff5 23 0x13a02053905380534052e0a240220021a021904180a13]⟩,⟨2,0x27b848ca65c2e7798baf6,0x110102011101,[.raw 2 0x35dfd5d 29 0x1390232381e35323414320531192d14230a22061a16190a1802106419]⟩,⟨2,0x2d788c6a9181b29ef44ce,0x1010200111,[.raw 2 0x3f77fd5 27 0x135020f3805370f3414330a2304210a2002190210060f060d2317]⟩,⟨2,0x7ac5fbb6df17617660d8,0x1001010101021,[.raw 2 0x1f7777d 32 0x50381e363735053314310f307d2c0a2446221c1a0e19081001be19012d020404]⟩,⟨2,0x25f7415fcc664ca131c3a,0x1000110111120,[.raw 2 0x1fd755f 23 0x53805320a2d052c1e240a23061a041814040f13013a02]⟩,⟨2,0x3615c7c2dd9d7e31e38ca,0x1001012100010,[.raw 2 0x1f777f7 29 0x32381e35323414320531192d14230a22061a16190a1802106419013902]⟩,⟨2,0xda9c687525c286271276,0x1011012000010,[.raw 2 0x1d77ff7 8 0x134020130020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11403.length) := [(0x46efae22837b0139a8f6c,12,16),(0x327ac38816d87c59a1af4,13,13),(0x66852da9f24a16b96194,13,25),(0x1dce1f5a76dddacbeb360,13,26),(0x6e1ce6f90b6ea2290300,13,33),(0x9fa6eb74692feac3fd6e,13,56),(0xf2e102ef93053f0406ac,13,58),(0x3441ce08c6f2ebfe18e7a,14,50),(0xccd69dca49e77399cb50,15,22),(0x26f12632bc9196776f8c0,15,56),(0x147384fd7c1aab0cb4480,16,26),(0x3e7c4d6a79eab1b6b26da,16,46),(0x370a52585f84ec09e19e,16,56),(0x14ca6ead400e2aef0d7ec,17,56),(0x14ca6ead400e2aef0d7ec,18,50),(0x25ad1a16a3c5a88f05146,18,52),(0xb4b2df64be52d782104c,19,45),(0x45c14f2105182d2c1d220,20,46),(0x7d9cf7748e6005721f6c,20,52),(0x40a6d657dd0175b6af738,20,56),(0x5ed4d3c812de983777d4,21,50),(0x43c3f1e6acc09836c43bc,22,35),(0x49afb249f7d2f2ff85126,22,44),(0x840dce37f390138726a00,22,46),(0x106277db183b0aed5de38,23,50),(0xf8caf7556e89e9bc3673c,24,24),(0x5fff38bd96d0a4b2d8370,24,25),(0x135e1ed90b567a99afa38,24,32),(0x123823276307a254d8c444,24,49),(0x10ba68d04ddb0c2165d844,24,52),(0x4b6d3e9b421ce57453eec,25,26),(0x3966cedc93e7d19350100,25,29),(0x4136eca2e10d828c47e4,25,41),(0x137307eeb3e1ed0fdd3c4,25,44),(0x8b854b3ebffd0f4aa49f0,26,35),(0x2d3b40558bbcde8071a98,26,44),(0xf4092f2f93d1257529a3e,26,46),(0x26123dc49e4a23fd40cba,26,52),(0x1654137b7bac1e647e8db4,26,56),(0x49a453adc9a44c2d3fc6,28,46),(0x67f4dd4d34d2887b2bbc,29,32),(0x853db2559ec145eb76f82,29,55),(0x13f79a39e6f6f8e103b00,29,56),(0x6486034c616c9f43e308,32,33),(0x177b38827a3d33ff2fd6,32,38),(0x5e950e200528e9202a810,33,33),(0x7443d3bc9aba50adb5efa,33,50),(0x51ca454e0569452aeb270,33,56),(0x211769d6ddf5d8d796152,35,39),(0x23aa0493db19d71e991a8,35,40),(0xcb9e70524dcb18dc9e16,35,41),(0x114c46e82661cfc4e5e22,35,42),(0x2c966ab8aa75bbe1817da,36,38),(0x10a7681d9999b2e4246a2,36,39),(0x89c1bae4c03c3d4d7f9c,36,42),(0x1bab4722571c5807f39fb,38,56),(0x11f389e71acd8fac8bac4,39,46),(0x124d68557b13d760bc90f,39,52),(0x16fc994eaf4e675dd4cc,40,44),(0x782bfc8dbd63d30d8a5b,40,46),(0x75a95452b74f801e69e1,40,48),(0x8b8b0927c80b6745663b,40,49),(0x8d45d9bd1a0dbbee4cd9,40,52),(0x35b5ba15200fd285b15,40,57),(0x98eebceaa661971454c,40,58),(0xced6a77843e53929d7e6,41,46),(0x74fbc773de6a82e2836c,41,52),(0x9135c8a6241a57e055ee,41,55),(0xcd6973ddf6462392ec78,41,56),(0x8c0607243a1814d0b049,41,58),(0x158191727bdb7c50028,42,45),(0x44dba25fa3413aa4884f,42,52),(0x4eba15cc17f345b1f4c1,42,54),(0x35debfb2cc5cd9a38e0d0,50,57)]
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
theorem conclusion : AffineWireTree.Solves t11403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11403

namespace W113Vega13.C00.N11404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7dee911c8514c97879f60,0x111021000011,[.raw 2 0x357dff5 30 0x53746360f355532502e142c03280a231c1d041c1416040e01fa19013a02]⟩,⟨2,0x31d01abad2e2c0c2aafe6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x9a55d5022908dcd94f9e,0x11012000111,[.raw 2 0x3d77fd5 12 0x13901350134060138020404]⟩,⟨2,0x5f3047976a3935283ec8e,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x16153fe38db55f8f6d88e,0x1001010111021,[.raw 2 0x1f7757d 25 0x53a0538053205300a2c0a22021d061a02190a041415012d02]⟩,⟨2,0x7d0b3f439d375151e89a,0x111201000011,[.raw 2 0x357dff5 29 0xf371e36053537330f324b2d1e2c012a0c1d0e1c021b040e7819013a02]⟩,⟨2,0x56d2e6e933baba6f1c792,0x1000120111100,[.raw 2 0x1fdf55f 30 0x13a02053746360f355532502e142c03280a231c1d041c1416040e01fa19]⟩,⟨2,0x527caf361af63ea69d0f4,0x1001010101120,[.raw 2 0x1f7775f 21 0x53805360f2d0a2c1423041a06180f0f0137020404]⟩,⟨2,0xafea304ca71f755e902,0x110201011101,[.raw 2 0x35fdd5d 16 0x13902013a013601340133012d02220c]⟩,⟨2,0x37ba66b3a2095ee0ee9ea,0x110102011101,[.raw 2 0x35dfd5d 29 0x1390232381e35323414320531192d14230a22061a16190a1802106419]⟩,⟨2,0xcaa45fd37559459e16e,0x1011012000010,[.raw 2 0x1d77ff7 8 0x134020130020204]⟩,⟨2,0x14f873c2366f5b97909c,0x110012000111,[.raw 2 0x35f7fd5 23 0x12e02053a05380f340f330a3102210220021904111e13]⟩,⟨2,0x1f97bf4b55b4cbe0216b6,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x127c0df28643b133ea9a,0x1010200111,[.raw 2 0x3f77fd5 27 0x135020f3805370f3414330a2304210a2002190210060f060d2317]⟩,⟨2,0x6ed271792656bfad6e9c,0x11010200111,[.raw 2 0x3d77fd5 10 0x135020a040138020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11404.length) := [(0x11c9ce645d863d7853f730,12,13),(0x18c6a5a92908b1c182780,12,15),(0xea21f042b99e1781a3f90,12,26),(0x298b7773a76e1b20830e8,13,13),(0xb1833fc4c87c0a0c6fc4,13,33),(0x9a66845c08c523bda9778,13,35),(0x7f5ac39344fadb35c309c,13,51),(0x63c643eb3560bac67a1f0,13,56),(0x9c6a16efc6ff250682d44,14,35),(0x98136d2fdb9101f9db5a,14,44),(0x13aa2caccb142c00ff85be,14,46),(0x3da7eb66a9369e6b4e9dc,14,52),(0x1e4ae710ac82af1e1d95e,14,54),(0x7f1a71b4dbafa9e1d3532,14,56),(0x647fa636ba0677814650,15,26),(0x950819ea8726120f2db84,15,44),(0xf5914b030d554e2654342,15,57),(0xcb97e46a7eac11699cf9c,15,58),(0x16725ef89ec270079334c,16,35),(0x5c4fd79dc9c8ff786a37a,16,45),(0x8dc35ba28da9e609be3b8,17,55),(0xee3e4b55b651b6189822,18,52),(0x3592636ea3c5527841014,21,44),(0xda4fe9899668deeec3306,22,46),(0x5c20bf1c71ffa82106d4,22,52),(0x40973df2915aa755db6dc,22,56),(0xde519d5a2e2d8ac482bfe,22,58),(0x1f42021dc25e59ea521ec,23,32),(0xd1e552fad8b9b3733d2fc,24,24),(0x61f1c49802ae3ba89b4,24,32),(0x10b4723d74ff184888ea,24,40),(0xfef0fd36abb0772ddabe,24,51),(0x16eef983a81d277308aa4c,24,52),(0x7a31f240942abbc536a98,25,29),(0x711cf3b7e53922d26307c,25,44),(0x225b4c8d8b9cf9ad2af90,25,51),(0x29ff6bb76c77e78e93d090,26,35),(0x5e4dc9fb88a7eb8ed3358,26,44),(0xcfc59c94bc3050b245266,26,56),(0x24f49f4965c9a4a070122,28,54),(0x4cd975cebd0effe226778,28,56),(0x1fae6d8cb6e9265b3496,29,55),(0x2a59fbb1b9aa9e3dab556,29,56),(0x148f00fe9d62ddef9e9b0,31,32),(0x454343465749a82a5b5ec,31,35),(0xc1bbd92e34baf4836e0ea,31,44),(0x7c7876cbae161d26875a2,31,45),(0xa147c0f428afe9f7122c,32,54),(0x929fa2c342c4e24b1e00,32,56),(0x117a14cd036ae33b76648,33,33),(0x3edecf0c8ceecb5811c04,33,44),(0x377e7f4c4b80341b79576,33,45),(0x26c7a5e649d77dd4f97d4,33,56),(0x22809fe186c31305921e78,34,58),(0x445fbbfd0b4c0a8a61300,35,39),(0x32bde90ac9e8af167ad30,35,40),(0xc8dbbf7896339ca9a7d6,35,41),(0x2ca84922cfd1b4f43990,38,51),(0x2ca19366d724c291d5d0,38,52),(0x5af214b2fb154a537447,38,53),(0x926d4e9e4cf2e5b457d7,38,55),(0x1b311daa6f033d01797b5,38,56),(0x745f3b64167a86eb5782,40,44),(0x4c368b7ce9d6786e6a8b,40,49),(0x878aa176b2177379db16,40,52),(0x12b9e20eb4b6e4a4958d3,40,53),(0x13a04f18cd36aa3ab8ac,40,57),(0x8263a1262bdd9d44cdeb,41,45),(0x72f9a0170b432bb1b922,42,45),(0x689df0417bbe07a715ce,42,52),(0xbb071d2b0914de321754,42,53),(0x46d830e6bc4a308ce7082,43,50),(0x154d7b2d11f025e5f915b,49,54),(0x3d8cf36a031768b6df69,50,57),(0x88f528d96a95ec182f2d5,54,54),(0x62505d211d25e20d4626d,56,57)]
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
theorem conclusion : AffineWireTree.Solves t11404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11404

namespace W113Vega13.C00.N11405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3eabee642dbe9d322,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xcf350c43a7b6f25a,0x1001010101120,[.raw 2 0x1f7775f 25 0xa3905380536052d0a2c0420041a021814020f130137020404]⟩,⟨2,0x3a5bc415de794980,0x1001010100120,[.raw 2 0x1f777df 21 0x139020204053905340a30052c0621021d020f0f0f]⟩,⟨2,0x3b82c99a7eca0f06c,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1390133012e06012a012901280127012614214620141a01af11]⟩,⟨2,0xeecf0ee2eecf280,0x110201010011,[.raw 2 0x35fddf5 21 0x137020404053805370535052c02200618020e0a0f]⟩,⟨2,0x2d3d411ddfcdc44f2,0x1011012000010,[.raw 2 0x1d77ff7 8 0x134020130020204]⟩,⟨2,0x18d29f9272f1c3f4c,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x9553ea3c8f61bc4c,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a012901280127012614214620141a01af1101390133012e06]⟩,⟨2,0x5b6d3b31a1dadca8,0x110012000111,[.raw 2 0x35f7fd5 23 0x12e0205380a340a330531022102200219021802111413]⟩,⟨2,0x2259fb6ab6e452a9e,0x110021000111,[.raw 2 0x35fdfd5 32 0x12e023739053805321e312330282c012828240621081d2e180c0f0a0d01871b]⟩,⟨2,0x48a9da58561d4252,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11405.length) := [(0x7b0d530bf9a4d5496,2,56),(0x66867bf8b5311c28,10,40),(0xde5aae4c150997070,10,54),(0x1205348520f5e0330,12,17),(0x1007bc7ab9c66f3d98,12,26),(0xa31c55d915390ca20,12,33),(0x3d5b4b135a86dac0,13,13),(0x2729171ee66e68990,13,14),(0x2ded464c1bbdbc558,13,29),(0xac22e10f174ac596,13,51),(0x2abcb8b73928274e4,13,56),(0x35c1ae92de2579a22,13,57),(0x3ac615a6270d239ec,14,15),(0x4cf260de0f3053288,14,24),(0x2347df0481fc7f43c,14,26),(0xd2bcde622c8350e8,14,36),(0x56c8160611e6817ee,14,46),(0x46900df010e7048ae,14,54),(0x54ce7978a0561f0a2,14,56),(0x3d2bb79883a2d4e66,14,57),(0x39ed30cf1b2b7810,15,17),(0x15ce16ace7fd27e0c,15,22),(0x38639a8fb4c811a74,15,24),(0x3719ee6cf9c30ee84,15,32),(0x661b4279e1f56310e,15,44),(0x2dd87b1c8df96fd0e,15,45),(0x2841c612151f458,15,52),(0x255d40d84b9771f2e,15,57),(0x3b5a0047fdc4847c0,18,35),(0x3475f6782cc534886,19,57),(0xcbcda8f315ef8d82,20,57),(0x56a7547ce86267bb4,21,57),(0x5f6df213428a75766,22,46),(0x46f44c1346e4ff6c,22,54),(0x2a765856f4a07a140,24,24),(0x1e0686b0f3d6ef5a8,24,34),(0x3b03f430c042ddec,24,38),(0x71d9af8709577e72,24,40),(0x62eb3e88f62cbcd6c,24,44),(0xdd0c8ee65a1669cba,24,57),(0x8288dfab87bc1290,25,29),(0x70d6198b35274f40,25,32),(0x87d7646d7a440272a,25,44),(0x94b4207228d72e0a,25,45),(0x3791a5af17b7caa0c,26,44),(0x248d39156b6bfcf04,26,47),(0x9729c04dca8047b48,26,57),(0xc5b0a590b0b953d6,28,46),(0x3a43e3d62e0565c,29,40),(0x196ce2984ed82dbe,29,47),(0x48af50b484c7e9ae0,29,51),(0x20f4666ac70ab740,29,55),(0x13db08e3055da1918,31,35),(0x11166e0254bdd49b4,32,32),(0x9d2728f5069c0d4,32,40),(0x1ac5538e1a2b5fc9c,32,46),(0x22a963256468032ac,33,35),(0x1807b9d4ef75cdf42,33,47),(0x38510ab95e40104a0,33,57),(0x5d3f9f100efdc3d9a,34,54),(0xf06f6fd9968602a0,35,38),(0x1326e6554429aefe6,35,40),(0x7420c688373f37514,35,54),(0x27e0889c55b219fa2,35,56),(0x2307e776c27def3f80,36,44),(0x927ed69a5fa745b3,38,52),(0x23fd65f36240169a,40,52),(0x10cea0d5cbebfe49,40,53),(0xc0f2f196562e0eb30,44,44),(0x10fa940e563882f479,44,46),(0x11b362306e2700388,44,47),(0x3560b0cc07a3493be,44,56),(0xe7a95d1b5a397902f,45,46),(0x3b7d4a3cbae9729c8,45,56),(0x3f8bcfcfce59cafac,46,50),(0x17ff287720e1e7069,47,51),(0x4769adcc746102a75,51,54),(0x64a46f2d34ce2dc,52,52),(0x35662121ac3ee8d2d,53,53),(0x35e91735707f2fd4,53,54),(0x79a357bb47d9f0991,53,55)]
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
theorem conclusion : AffineWireTree.Solves t11405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11405

namespace W113Vega13.C00.N11407
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11407.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4712e,0x110201000110,[.raw 2 0x35fdfd7 36 0x12d0201af3501fa3301af2f01af2c0329112805bc241e1f461d641a01aa184617088119]⟩,⟨2,0x2c3f0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,65868,0x121011000011,[.raw 2 0x3775ff5 10 0x1330132012e06013602]⟩,⟨2,0x1a310,0x1021011000011,[.raw 2 0x1f75ff5 6 0x12b02013702]⟩,⟨2,0x22ae2,0x1001210111001,[.raw 2 0x1f7757d 36 0x1af3501fa3301af2f01af2c0329112805bc241e1f461d641a01aa184617088119012d02]⟩,⟨2,52240,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1360201330132012e06]⟩,⟨2,72351,0x120100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,22977,0x1001010200111,[.raw 2 0x1f77fd5 12 0x135020c0401360132013006]⟩,⟨2,64884,0x110100211100,[.raw 2 0x35dfd5f 12 0x13702013501340130020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11407.length) := [(3579,0,0),(7545,0,1),(7322,0,2),(8780,0,3),(8679,0,4),(8615,0,5),(7920,0,6),(7250,0,7),(6852,0,8),(7934,0,9),(8490,0,10),(7931,0,11),(7992,0,12),(0x2db90f,0,47),(3798,1,1),(8790,1,2),(7742,1,3),(8242,1,4),(8517,1,5),(6253,1,6),(8196,1,7),(8191,1,8),(8641,1,9),(6651,1,10),(7512,1,11),(9002,1,12),(5397,2,2),(8243,2,3),(9004,2,4),(8485,2,5),(5454,2,6),(8429,2,7),(6548,2,8),(6550,2,9),(8111,2,10),(8678,2,11),(9161,2,12),(0x95bdd4,2,34),(0xf1402,2,36),(0x12bb3b,2,47),(0x6674e,2,50),(3246,3,3),(6934,3,4),(7068,3,5),(7742,3,6),(8748,3,7),(9178,3,8),(8162,3,9),(6679,3,10),(7470,3,11),(7868,3,12),(87506,3,55),(4023,4,4),(6792,4,5),(7298,4,6),(8888,4,7),(7996,4,8),(7204,4,9),(8203,4,10),(8604,4,11),(7368,4,12),(0x2c9385,4,45),(0x139604,4,47),(3343,5,5),(7974,5,6),(8410,5,7),(8625,5,8),(7126,5,9),(8073,5,10),(8354,5,11),(7048,5,12),(4451,6,6),(7611,6,7),(9190,6,8),(9673,6,9),(7105,6,10),(6724,6,11),(7125,6,12),(3840,7,7),(6248,7,8),(6655,7,9),(9077,7,10),(8178,7,11),(8010,7,12),(3356,8,8),(7518,8,9),(8641,8,10),(7610,8,11),(7862,8,12),(3735,9,9),(8959,9,10),(8484,9,11),(6725,9,12),(3042,10,10),(6871,10,11),(8877,10,12),(3929,11,11),(9110,11,12),(3505,12,12),(59092,12,53),(0x2d37f,13,44),(13986,13,51),(32698,13,53),(88355,14,44),(0x3f0d7,15,44),(35843,17,29),(0x24751,17,50),(20271,18,29),(0xed0cc,24,35),(0x7edb5,24,44),(0x3c50e,24,46),(0x43af3,24,55),(0x23824,25,44),(38143,25,45),(0x21ccc,25,51),(9401,25,53),(0x598d3,26,45),(53423,26,46),(0x50db0,27,44),(66890,29,33),(0x54ad8,29,35),(0x2da9e,29,48),(56037,31,44),(0x8fdd7,32,34),(0x12fa1d,32,36),(27633,32,44),(42472,32,55),(65344,33,34),(0x64a2b,33,35),(0x73f3e,33,45),(52852,33,50),(37016,33,55),(0x338b4,34,49),(58338,34,52),(0x385a5,34,54),(0x3dbd78,35,36),(0x3fa79,35,48),(0x2f5fe6,35,50),(0xcf6f4,36,44),(0x3144c,36,45),(88870,36,53),(0x712bb,36,54),(0x1bbca,36,55),(7769,38,44),(0x31c3a,44,45),(0x1f23be,44,46),(0x6910d,44,52),(0x151488,45,45),(0xe8743,45,50),(0x4ae62,45,52),(0x49b9d,46,53),(0x58ed4,46,55),(0xbde22,47,51),(0x8255f,47,54),(0x1e29d,48,51),(0x4b20a,48,54),(37072,48,55),(99075,49,51),(0xb166a,51,51),(0x225945,51,52),(0x54978,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18466,![2,-4,0,-2,-2,0,-1,3,2,0,1,-1,-1]),(328,![1,7,40,-7,30,-2,-39,24,-10,-11,1,9,10]),(93182,![1,-3,-2,4,3,-1,-1,-1,3,0,0,1,2]),(0x1d81e,![2,-2,1,-3,-1,-2,-2,4,4,1,-1,-1,-2]),(416,![20,-21,12,-26,-10,-19,-24,40,39,12,-13,-5,-19]),(330,![15,14,40,-17,11,-2,-23,3,-21,-2,-11,31,34]),(12,![20,39,11,-12,-32,-40,28,-4,4,-39,30,29,-33]),(338,![12,-30,9,-8,9,-4,-13,40,5,-11,13,-6,-17]),(0x24915,![1,-2,-4,-1,1,-1,3,0,0,3,0,0,-1]),(7,![11,-20,-40,-9,11,-9,26,-4,3,26,0,-1,-13]),(589,![22,-1,13,-34,-3,-6,0,12,8,14,-40,-7,33]),(21143,![2,-3,-1,4,2,2,-2,-2,3,-1,-1,-3,2])]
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
theorem conclusion : AffineWireTree.Solves t11407 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11407

namespace W113Vega13.C00.N11408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x20f89,0x1001012000011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,33258,0x1001010200011,[.raw 2 0x1f77ff5 24 0x137022204012a012901280127012614214620141a01af11]⟩,⟨2,49157,0x110201000110,[.raw 2 0x35fdfd7 36 0x12d0201af3501fa3301af2f01af2c0329112805bc241e1f461d641a01aa184617088119]⟩,⟨2,0x24d81,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013702220204020308]⟩,⟨2,0x1f941,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020131020c04]⟩,⟨2,0x205c5,0x121011000011,[.raw 2 0x3775ff5 10 0x1330132012e06013602]⟩,⟨2,26779,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013102]⟩,⟨2,0x19cc1,0x1001010111021,[.raw 2 0x1f7757d 12 0x13702220204020308012d02]⟩,⟨2,0x18e6c,0x1001210111001,[.raw 2 0x1f7757d 36 0x1af3501fa3301af2f01af2c0329112805bc241e1f461d641a01aa184617088119012d02]⟩,⟨2,0x2107a,0x2110100111100,[.raw 2 0x35df55f 10 0x136012f012d06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11408.length) := [(14277,0,0),(25446,0,1),(27706,0,2),(25721,0,3),(26666,0,4),(26099,0,5),(26230,0,6),(28048,0,7),(27907,0,8),(27128,0,9),(27220,0,10),(27200,0,11),(26468,0,12),(0x71822,0,34),(0x6c502,0,44),(0xcb3ad,0,50),(14297,1,1),(26232,1,2),(28001,1,3),(27554,1,4),(27305,1,5),(27432,1,6),(25676,1,7),(25733,1,8),(26660,1,9),(26306,1,10),(26856,1,11),(27292,1,12),(13906,2,2),(26099,2,3),(26797,2,4),(26226,2,5),(26206,2,6),(27766,2,7),(27520,2,8),(26952,2,9),(26898,2,10),(26830,2,11),(26700,2,12),(0x4462a0,2,34),(0x357bd6,2,45),(13818,3,3),(27157,3,4),(27349,3,5),(27495,3,6),(25845,3,7),(26052,3,8),(26754,3,9),(26467,3,10),(26659,3,11),(27271,3,12),(0x4d7a2,3,54),(13673,4,4),(26871,4,5),(26914,4,6),(26454,4,7),(26503,4,8),(26858,4,9),(26571,4,10),(27028,4,11),(27097,4,12),(0x262c9,4,17),(0x2ec49,4,26),(0x5e3be3,4,35),(0x2ef429,4,51),(94832,4,53),(13621,5,5),(27357,5,6),(26276,5,7),(26451,5,8),(26857,5,9),(26777,5,10),(26597,5,11),(26934,5,12),(13631,6,6),(26180,6,7),(26279,6,8),(26714,6,9),(26886,6,10),(26984,6,11),(26900,6,12),(13991,7,7),(27818,7,8),(27030,7,9),(27152,7,10),(26846,7,11),(26638,7,12),(0x19fe2e,7,44),(13830,8,8),(26963,8,9),(27201,8,10),(26951,8,11),(26610,8,12),(13433,9,9),(26976,9,10),(27062,9,11),(26844,9,12),(13486,10,10),(26716,10,11),(26822,10,12),(13422,11,11),(26790,11,12),(0x5f496,11,45),(0x1b30af,11,54),(13378,12,12),(7588,13,24),(0x4127a,13,44),(0x355a9,13,53),(60235,14,24),(50061,14,29),(0x73d98,14,34),(0x53def,14,44),(0x95ca0,15,44),(96271,17,47),(65454,18,29),(0x92db6,24,34),(0x8d8a7,24,35),(47834,24,44),(0x4fd35,24,46),(0x33f5d,24,47),(0x43af3,24,53),(0x1e3fb,24,54),(0x42eef,25,44),(0x29f1c,26,44),(0x18d39,26,47),(0x1a560,29,32),(1995,29,40),(0x4d163,29,45),(0x2d463,29,47),(0x2d790,29,50),(98073,29,53),(34625,29,55),(0x235970,32,34),(0x3a727,32,50),(27639,33,50),(0x10e93d,34,45),(0x6f71b,34,51),(0x25a3c2,34,53),(0x8dc44,34,55),(0x637a8,35,36),(0x182005,35,47),(0x3480b0,35,55),(0x4c104,36,44),(0xe962f,36,51),(0x59b97,36,53),(11792,40,51),(0x2dfde,44,46),(0xbae7a,44,53),(0x880cc,44,54),(0x28f94,44,55),(82571,45,46),(0x5ba70,45,47),(0xfb17c,45,50),(0xf37b8,45,54),(0x8aea4,47,51),(0x85c6f,47,55),(19774,48,51),(0xe7245,48,54),(0x11962f,50,51),(0x72e86,50,53),(0xe18f3,51,51),(0xa533c,51,52),(0x4b03f,51,54),(0x100b24,53,55),(57505,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(464,![25,-40,7,-20,-20,-4,-6,23,21,3,15,-1,-11]),(65678,![2,2,2,-3,2,-1,-3,1,1,-2,-1,3,4]),(990,![40,-19,38,-30,7,-28,-28,32,26,5,-1,8,-4]),(358,![3,10,11,-14,-11,11,-2,-5,-8,-9,-12,12,40]),(1619,![40,12,-17,-2,18,-12,20,-18,-18,8,-5,35,-9]),(97460,![0,0,2,3,-1,2,-3,1,-2,-3,3,4,-2]),(186,![0,2,15,27,-6,24,-34,8,-17,-27,31,40,-18])]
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
theorem conclusion : AffineWireTree.Solves t11408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11408

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11408 : AffineWireTree.Solves t11408 goal := N11408.conclusion
theorem solve11407 : AffineWireTree.Solves t11407 goal := N11407.conclusion
theorem solve11406 : AffineWireTree.Solves t11406 goal := AffineWireTree.combine t11406 l11406 goal solve11407 solve11408
theorem solve11405 : AffineWireTree.Solves t11405 goal := N11405.conclusion
theorem solve11404 : AffineWireTree.Solves t11404 goal := N11404.conclusion
theorem solve11403 : AffineWireTree.Solves t11403 goal := N11403.conclusion
theorem solve11402 : AffineWireTree.Solves t11402 goal := AffineWireTree.combine t11402 l11402 goal solve11403 solve11404
theorem solve11401 : AffineWireTree.Solves t11401 goal := AffineWireTree.combine t11401 l11401 goal solve11402 solve11405
theorem solve11400 : AffineWireTree.Solves t11400 goal := N11400.conclusion
theorem solve11399 : AffineWireTree.Solves t11399 goal := AffineWireTree.combine t11399 l11399 goal solve11400 solve11401
theorem solve11398 : AffineWireTree.Solves t11398 goal := N11398.conclusion
theorem solve11397 : AffineWireTree.Solves t11397 goal := AffineWireTree.combine t11397 l11397 goal solve11398 solve11399
theorem solve11396 : AffineWireTree.Solves t11396 goal := AffineWireTree.combine t11396 l11396 goal solve11397 solve11406
theorem solve11395 : AffineWireTree.Solves t11395 goal := N11395.conclusion
theorem solve11394 : AffineWireTree.Solves t11394 goal := N11394.conclusion
theorem solve11393 : AffineWireTree.Solves t11393 goal := AffineWireTree.combine t11393 l11393 goal solve11394 solve11395
theorem solve11392 : AffineWireTree.Solves t11392 goal := AffineWireTree.combine t11392 l11392 goal solve11393 solve11396
theorem solve11391 : AffineWireTree.Solves t11391 goal := N11391.conclusion
theorem solve11390 : AffineWireTree.Solves t11390 goal := N11390.conclusion
theorem solve11389 : AffineWireTree.Solves t11389 goal := AffineWireTree.combine t11389 l11389 goal solve11390 solve11391
theorem solve11388 : AffineWireTree.Solves t11388 goal := N11388.conclusion
theorem solve11387 : AffineWireTree.Solves t11387 goal := AffineWireTree.combine t11387 l11387 goal solve11388 solve11389
theorem solve11386 : AffineWireTree.Solves t11386 goal := N11386.conclusion
theorem solve11385 : AffineWireTree.Solves t11385 goal := N11385.conclusion
theorem solve11384 : AffineWireTree.Solves t11384 goal := AffineWireTree.combine t11384 l11384 goal solve11385 solve11386
theorem solve11383 : AffineWireTree.Solves t11383 goal := N11383.conclusion
theorem solve11382 : AffineWireTree.Solves t11382 goal := N11382.conclusion
theorem solve11381 : AffineWireTree.Solves t11381 goal := N11381.conclusion
theorem solve11380 : AffineWireTree.Solves t11380 goal := N11380.conclusion
theorem solve11379 : AffineWireTree.Solves t11379 goal := AffineWireTree.combine t11379 l11379 goal solve11380 solve11381
theorem solve11378 : AffineWireTree.Solves t11378 goal := AffineWireTree.combine t11378 l11378 goal solve11379 solve11382
theorem solve11377 : AffineWireTree.Solves t11377 goal := AffineWireTree.combine t11377 l11377 goal solve11378 solve11383
theorem solve11376 : AffineWireTree.Solves t11376 goal := AffineWireTree.combine t11376 l11376 goal solve11377 solve11384
theorem solve11375 : AffineWireTree.Solves t11375 goal := AffineWireTree.combine t11375 l11375 goal solve11376 solve11387
theorem solve11374 : AffineWireTree.Solves t11374 goal := N11374.conclusion
theorem solve11373 : AffineWireTree.Solves t11373 goal := AffineWireTree.combine t11373 l11373 goal solve11374 solve11375
theorem solve11372 : AffineWireTree.Solves t11372 goal := AffineWireTree.combine t11372 l11372 goal solve11373 solve11392
theorem solve11371 : AffineWireTree.Solves t11371 goal := N11371.conclusion
theorem solve11370 : AffineWireTree.Solves t11370 goal := N11370.conclusion
theorem solve11369 : AffineWireTree.Solves t11369 goal := AffineWireTree.combine t11369 l11369 goal solve11370 solve11371
theorem solve11368 : AffineWireTree.Solves t11368 goal := N11368.conclusion
theorem solve11367 : AffineWireTree.Solves t11367 goal := AffineWireTree.combine t11367 l11367 goal solve11368 solve11369
theorem solve11366 : AffineWireTree.Solves t11366 goal := N11366.conclusion
theorem solve11365 : AffineWireTree.Solves t11365 goal := AffineWireTree.combine t11365 l11365 goal solve11366 solve11367
theorem solve11364 : AffineWireTree.Solves t11364 goal := N11364.conclusion
theorem solve11363 : AffineWireTree.Solves t11363 goal := N11363.conclusion
theorem solve11362 : AffineWireTree.Solves t11362 goal := AffineWireTree.combine t11362 l11362 goal solve11363 solve11364
theorem solve11361 : AffineWireTree.Solves t11361 goal := N11361.conclusion
theorem solve11360 : AffineWireTree.Solves t11360 goal := AffineWireTree.combine t11360 l11360 goal solve11361 solve11362
theorem solve11359 : AffineWireTree.Solves t11359 goal := N11359.conclusion
theorem solve11358 : AffineWireTree.Solves t11358 goal := N11358.conclusion
theorem solve11357 : AffineWireTree.Solves t11357 goal := AffineWireTree.combine t11357 l11357 goal solve11358 solve11359
theorem solve11356 : AffineWireTree.Solves t11356 goal := N11356.conclusion
theorem solve11355 : AffineWireTree.Solves t11355 goal := N11355.conclusion
theorem solve11354 : AffineWireTree.Solves t11354 goal := AffineWireTree.combine t11354 l11354 goal solve11355 solve11356
theorem solve11353 : AffineWireTree.Solves t11353 goal := N11353.conclusion
theorem solve11352 : AffineWireTree.Solves t11352 goal := AffineWireTree.combine t11352 l11352 goal solve11353 solve11354
theorem solve11351 : AffineWireTree.Solves t11351 goal := AffineWireTree.combine t11351 l11351 goal solve11352 solve11357
theorem solve11350 : AffineWireTree.Solves t11350 goal := N11350.conclusion
theorem solve11349 : AffineWireTree.Solves t11349 goal := N11349.conclusion
theorem solve11348 : AffineWireTree.Solves t11348 goal := AffineWireTree.combine t11348 l11348 goal solve11349 solve11350
theorem solve11347 : AffineWireTree.Solves t11347 goal := AffineWireTree.combine t11347 l11347 goal solve11348 solve11351
theorem solve11346 : AffineWireTree.Solves t11346 goal := AffineWireTree.combine t11346 l11346 goal solve11347 solve11360
theorem solve11345 : AffineWireTree.Solves t11345 goal := AffineWireTree.combine t11345 l11345 goal solve11346 solve11365
theorem solve11344 : AffineWireTree.Solves t11344 goal := AffineWireTree.combine t11344 l11344 goal solve11345 solve11372
theorem solve11343 : AffineWireTree.Solves t11343 goal := N11343.conclusion
theorem solve11342 : AffineWireTree.Solves t11342 goal := N11342.conclusion
theorem solve11341 : AffineWireTree.Solves t11341 goal := N11341.conclusion
theorem solve11340 : AffineWireTree.Solves t11340 goal := N11340.conclusion
theorem solve11339 : AffineWireTree.Solves t11339 goal := N11339.conclusion
theorem solve11338 : AffineWireTree.Solves t11338 goal := AffineWireTree.combine t11338 l11338 goal solve11339 solve11340
theorem solve11337 : AffineWireTree.Solves t11337 goal := AffineWireTree.combine t11337 l11337 goal solve11338 solve11341
theorem solve11336 : AffineWireTree.Solves t11336 goal := N11336.conclusion
theorem solve11335 : AffineWireTree.Solves t11335 goal := AffineWireTree.combine t11335 l11335 goal solve11336 solve11337
theorem solve11334 : AffineWireTree.Solves t11334 goal := AffineWireTree.combine t11334 l11334 goal solve11335 solve11342
theorem solve11333 : AffineWireTree.Solves t11333 goal := AffineWireTree.combine t11333 l11333 goal solve11334 solve11343
theorem solve11332 : AffineWireTree.Solves t11332 goal := N11332.conclusion
theorem solve11331 : AffineWireTree.Solves t11331 goal := AffineWireTree.combine t11331 l11331 goal solve11332 solve11333
theorem solve11330 : AffineWireTree.Solves t11330 goal := N11330.conclusion
theorem solve11329 : AffineWireTree.Solves t11329 goal := N11329.conclusion
theorem solve11328 : AffineWireTree.Solves t11328 goal := N11328.conclusion
theorem solve11327 : AffineWireTree.Solves t11327 goal := N11327.conclusion
theorem solve11326 : AffineWireTree.Solves t11326 goal := AffineWireTree.combine t11326 l11326 goal solve11327 solve11328
theorem solve11325 : AffineWireTree.Solves t11325 goal := AffineWireTree.combine t11325 l11325 goal solve11326 solve11329
theorem solve11324 : AffineWireTree.Solves t11324 goal := N11324.conclusion
theorem solve11323 : AffineWireTree.Solves t11323 goal := AffineWireTree.combine t11323 l11323 goal solve11324 solve11325
theorem solve11322 : AffineWireTree.Solves t11322 goal := N11322.conclusion
theorem solve11321 : AffineWireTree.Solves t11321 goal := AffineWireTree.combine t11321 l11321 goal solve11322 solve11323
theorem solve11320 : AffineWireTree.Solves t11320 goal := N11320.conclusion
theorem solve11319 : AffineWireTree.Solves t11319 goal := AffineWireTree.combine t11319 l11319 goal solve11320 solve11321
theorem solve11318 : AffineWireTree.Solves t11318 goal := AffineWireTree.combine t11318 l11318 goal solve11319 solve11330
theorem solve11317 : AffineWireTree.Solves t11317 goal := N11317.conclusion
theorem solve11316 : AffineWireTree.Solves t11316 goal := N11316.conclusion
theorem solve11315 : AffineWireTree.Solves t11315 goal := AffineWireTree.combine t11315 l11315 goal solve11316 solve11317
theorem solve11314 : AffineWireTree.Solves t11314 goal := N11314.conclusion
theorem solve11313 : AffineWireTree.Solves t11313 goal := AffineWireTree.combine t11313 l11313 goal solve11314 solve11315
theorem solve11312 : AffineWireTree.Solves t11312 goal := N11312.conclusion
theorem solve11311 : AffineWireTree.Solves t11311 goal := AffineWireTree.combine t11311 l11311 goal solve11312 solve11313
theorem solve11310 : AffineWireTree.Solves t11310 goal := N11310.conclusion
theorem solve11309 : AffineWireTree.Solves t11309 goal := AffineWireTree.combine t11309 l11309 goal solve11310 solve11311
theorem solve11308 : AffineWireTree.Solves t11308 goal := N11308.conclusion
theorem solve11307 : AffineWireTree.Solves t11307 goal := N11307.conclusion
theorem solve11306 : AffineWireTree.Solves t11306 goal := AffineWireTree.combine t11306 l11306 goal solve11307 solve11308
theorem solve11305 : AffineWireTree.Solves t11305 goal := AffineWireTree.combine t11305 l11305 goal solve11306 solve11309
theorem solve11304 : AffineWireTree.Solves t11304 goal := AffineWireTree.combine t11304 l11304 goal solve11305 solve11318
theorem solve11303 : AffineWireTree.Solves t11303 goal := AffineWireTree.combine t11303 l11303 goal solve11304 solve11331
theorem solve11302 : AffineWireTree.Solves t11302 goal := N11302.conclusion
theorem solve11301 : AffineWireTree.Solves t11301 goal := N11301.conclusion
theorem solve11300 : AffineWireTree.Solves t11300 goal := AffineWireTree.combine t11300 l11300 goal solve11301 solve11302
theorem solve11299 : AffineWireTree.Solves t11299 goal := AffineWireTree.combine t11299 l11299 goal solve11300 solve11303
theorem solve11298 : AffineWireTree.Solves t11298 goal := AffineWireTree.combine t11298 l11298 goal solve11299 solve11344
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
    have v11198 : Valid t11198 x := by
      refine push_valid 38 t11068 ⟨negLinear l11068, true⟩ x v11068 ?_
      change 0 < evalLinear (negLinear l11068) x
      rw [evalLinear_neg, e11068]
      exact neg_pos.mpr (hneg 5766 (by decide))
    have e11198 : evalLinear l11198 x = signedMass w 7303 := eval_mask w 7303 l11198 (by decide +kernel)
    have v11298 : Valid t11298 x := by
      refine push_valid 38 t11198 ⟨negLinear l11198, true⟩ x v11198 ?_
      change 0 < evalLinear (negLinear l11198) x
      rw [evalLinear_neg, e11198]
      exact neg_pos.mpr (hneg 7303 (by decide))
    exact solve11298 x (fun j => hw.nonneg _) (weights_mass w hw) v11298
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
