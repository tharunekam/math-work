import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
def t1214 := AffineClosure.positive t1213 l1213
def l1214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1215 := AffineClosure.positive t1214 l1214
def l1215 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1216 := AffineClosure.positive t1215 l1215
def l1216 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1217 := AffineClosure.positive t1216 l1216
def l1217 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1218 := AffineClosure.positive t1217 l1217
def l1218 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1219 := AffineClosure.positive t1218 l1218
def l1219 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t1220 := AffineClosure.positive t1219 l1219
def l1220 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t1221 := AffineClosure.positive t1220 l1220
def t1222 := AffineClosure.negative t1220 l1220
def l1222 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1223 := AffineClosure.positive t1222 l1222
def l1223 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1224 := AffineClosure.positive t1223 l1223
def l1224 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1225 := AffineClosure.positive t1224 l1224
def t1226 := AffineClosure.negative t1224 l1224
def t1227 := AffineClosure.negative t1223 l1223
def t1228 := AffineClosure.negative t1222 l1222
def l1228 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1229 := AffineClosure.positive t1228 l1228
def l1229 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t1230 := AffineClosure.positive t1229 l1229
def l1230 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1231 := AffineClosure.positive t1230 l1230
def t1232 := AffineClosure.negative t1230 l1230
def t1233 := AffineClosure.negative t1229 l1229
def t1234 := AffineClosure.negative t1228 l1228
def l1234 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1235 := AffineClosure.positive t1234 l1234
def t1236 := AffineClosure.negative t1234 l1234
def t1237 := AffineClosure.negative t1219 l1219
def l1237 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1238 := AffineClosure.positive t1237 l1237
def l1238 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1239 := AffineClosure.positive t1238 l1238
def l1239 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1240 := AffineClosure.positive t1239 l1239
def l1240 : Linear 13 := ![-1,1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t1241 := AffineClosure.positive t1240 l1240
def l1241 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1242 := AffineClosure.positive t1241 l1241
def t1243 := AffineClosure.negative t1241 l1241
def t1244 := AffineClosure.negative t1240 l1240
def l1244 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t1245 := AffineClosure.positive t1244 l1244
def l1245 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1246 := AffineClosure.positive t1245 l1245
def l1246 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1247 := AffineClosure.positive t1246 l1246
def t1248 := AffineClosure.negative t1246 l1246
def l1248 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,-1,-1,1,1,-1]
def t1249 := AffineClosure.positive t1248 l1248
def t1250 := AffineClosure.negative t1248 l1248
def l1250 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1251 := AffineClosure.positive t1250 l1250
def t1252 := AffineClosure.negative t1250 l1250
def l1252 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1253 := AffineClosure.positive t1252 l1252
def t1254 := AffineClosure.negative t1252 l1252
def t1255 := AffineClosure.negative t1245 l1245
def t1256 := AffineClosure.negative t1244 l1244
def l1256 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1257 := AffineClosure.positive t1256 l1256
def t1258 := AffineClosure.negative t1256 l1256
def t1259 := AffineClosure.negative t1239 l1239
def l1259 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1260 := AffineClosure.positive t1259 l1259
def l1260 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t1261 := AffineClosure.positive t1260 l1260
def t1262 := AffineClosure.negative t1260 l1260
def l1262 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1263 := AffineClosure.positive t1262 l1262
def t1264 := AffineClosure.negative t1262 l1262
def l1264 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t1265 := AffineClosure.positive t1264 l1264
def t1266 := AffineClosure.negative t1264 l1264
def t1267 := AffineClosure.negative t1259 l1259
def t1268 := AffineClosure.negative t1238 l1238
def t1269 := AffineClosure.negative t1237 l1237
def t1270 := AffineClosure.negative t1218 l1218
def l1270 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1271 := AffineClosure.positive t1270 l1270
def l1271 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t1272 := AffineClosure.positive t1271 l1271
def l1272 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1273 := AffineClosure.positive t1272 l1272
def t1274 := AffineClosure.negative t1272 l1272
def l1274 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1275 := AffineClosure.positive t1274 l1274
def t1276 := AffineClosure.negative t1274 l1274
def t1277 := AffineClosure.negative t1271 l1271
def l1277 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1278 := AffineClosure.positive t1277 l1277
def l1278 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1279 := AffineClosure.positive t1278 l1278
def t1280 := AffineClosure.negative t1278 l1278
def t1281 := AffineClosure.negative t1277 l1277
def l1281 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1282 := AffineClosure.positive t1281 l1281
def l1282 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1283 := AffineClosure.positive t1282 l1282
def l1283 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1284 := AffineClosure.positive t1283 l1283
def t1285 := AffineClosure.negative t1283 l1283
def l1285 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1286 := AffineClosure.positive t1285 l1285
def t1287 := AffineClosure.negative t1285 l1285
def t1288 := AffineClosure.negative t1282 l1282
def l1288 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1289 := AffineClosure.positive t1288 l1288
def l1289 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1290 := AffineClosure.positive t1289 l1289
def t1291 := AffineClosure.negative t1289 l1289
def t1292 := AffineClosure.negative t1288 l1288
def t1293 := AffineClosure.negative t1281 l1281
def l1293 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1294 := AffineClosure.positive t1293 l1293
def t1295 := AffineClosure.negative t1293 l1293
def l1295 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1296 := AffineClosure.positive t1295 l1295
def l1296 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1297 := AffineClosure.positive t1296 l1296
def l1297 : Linear 13 := ![1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t1298 := AffineClosure.positive t1297 l1297
def t1299 := AffineClosure.negative t1297 l1297
def t1300 := AffineClosure.negative t1296 l1296
def t1301 := AffineClosure.negative t1295 l1295
def l1301 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1302 := AffineClosure.positive t1301 l1301
def l1302 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t1303 := AffineClosure.positive t1302 l1302
def l1303 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,-1,-1,1,1]
def t1304 := AffineClosure.positive t1303 l1303
def t1305 := AffineClosure.negative t1303 l1303
def t1306 := AffineClosure.negative t1302 l1302
def t1307 := AffineClosure.negative t1301 l1301
def l1307 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1308 := AffineClosure.positive t1307 l1307
def l1308 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1309 := AffineClosure.positive t1308 l1308
def l1309 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t1310 := AffineClosure.positive t1309 l1309
def t1311 := AffineClosure.negative t1309 l1309
def l1311 : Linear 13 := ![1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1312 := AffineClosure.positive t1311 l1311
def l1312 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t1313 := AffineClosure.positive t1312 l1312
def t1314 := AffineClosure.negative t1312 l1312
def t1315 := AffineClosure.negative t1311 l1311
def t1316 := AffineClosure.negative t1308 l1308
def l1316 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1317 := AffineClosure.positive t1316 l1316
def t1318 := AffineClosure.negative t1316 l1316
def t1319 := AffineClosure.negative t1307 l1307
def t1320 := AffineClosure.negative t1270 l1270
def l1320 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1321 := AffineClosure.positive t1320 l1320
def t1322 := AffineClosure.negative t1320 l1320
def l1322 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t1323 := AffineClosure.positive t1322 l1322
def l1323 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1324 := AffineClosure.positive t1323 l1323
def t1325 := AffineClosure.negative t1323 l1323
def t1326 := AffineClosure.negative t1322 l1322
end W113Vega13.C08

namespace W113Vega13.C08.N1221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1a684,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201350130012f06]⟩,⟨2,5788,0x1001100111200,[.raw 2 0x1f5f57f 10 0x135012f012e06013002]⟩,⟨2,0x346d8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,14673,0x100101111200,[.raw 2 0x37dd57f 10 0x1350130012e06012f02]⟩,⟨2,35288,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,76235,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,88859,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x22538,0x110210001110,[.raw 2 0x35f7f57 11 0x133021935012b012a1907]⟩,⟨2,43425,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1935012b012a1907013302]⟩,⟨2,0x19f64,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,3752,0x110210000111,[.raw 2 0x35f7fd5 11 0x1933012b012a1907013502]⟩,⟨2,9138,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,95454,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,57542,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1221.length) := [(1743,0,0),(1810,0,1),(1526,0,2),(1521,0,3),(2454,0,4),(3051,0,5),(2668,0,6),(3424,0,7),(2902,0,8),(3188,0,9),(3273,0,10),(1767,0,11),(1903,0,12),(1900,1,1),(2996,1,2),(2985,1,3),(3564,1,4),(1892,1,5),(2432,1,6),(1228,1,7),(1911,1,8),(1540,1,9),(1397,1,10),(3809,1,11),(3741,1,12),(57326,1,13),(44637,1,38),(0x10fd9c,1,45),(1565,2,2),(2902,2,3),(1824,2,4),(2532,2,5),(2656,2,6),(2426,2,7),(2614,2,8),(2427,2,9),(2467,2,10),(3011,2,11),(2921,2,12),(14068,2,45),(1702,3,3),(1965,3,4),(2412,3,5),(2537,3,6),(2367,3,7),(2448,3,8),(2578,3,9),(2406,3,10),(3296,3,11),(3174,3,12),(70729,3,13),(53900,3,38),(81789,3,40),(64856,3,43),(1945,4,4),(2373,4,5),(2758,4,6),(1694,4,7),(2235,4,8),(2043,4,9),(1807,4,10),(3733,4,11),(3709,4,12),(1331,5,5),(2395,5,6),(2890,5,7),(2716,5,8),(2697,5,9),(2853,5,10),(1626,5,11),(1721,5,12),(1256,6,6),(2346,6,7),(2496,6,8),(2374,6,9),(2405,6,10),(2375,6,11),(2317,6,12),(1842,7,7),(2920,7,8),(3203,7,9),(3477,7,10),(911,7,11),(985,7,12),(1393,8,8),(2663,8,9),(2878,8,10),(1667,8,11),(1683,8,12),(1536,9,9),(3119,9,10),(1565,9,11),(1596,9,12),(1662,10,10),(1136,10,11),(1212,10,12),(2217,11,11),(4242,11,12),(2071,12,12),(73653,13,39),(0x2da5e,13,49),(17233,15,43),(5231,20,35),(46275,24,36),(0x65cd6,24,45),(0x2b9c4,24,51),(53280,25,29),(9215,25,43),(56808,25,50),(0x6a75f,25,51),(11480,29,43),(0x1ff4c,29,44),(0x4e47a,29,45),(0x7ab96,29,51),(7002,29,52),(31865,29,53),(4936,32,43),(20073,32,49),(0x2e326,32,51),(71914,34,43),(79311,34,48),(0x45d78,34,52),(0x1b88ed,35,47),(0x105bf6,35,50),(0x275928,35,53),(0x23902,36,43),(0x2c2986,36,44),(0xc1569,36,52),(0x1fa78,36,53),(0x42ea4,37,52),(11715,38,39),(15148,38,49),(0x84fa3,39,45),(0x5c9f2,39,51),(3881,40,52),(228,41,43),(43059,41,45),(4111,41,51),(485,43,43),(4841,43,44),(38258,43,45),(44681,43,50),(39346,43,53),(0x2f163,44,49),(0xc53b1,44,50),(0xf15fb,45,45),(0x464c3,45,46),(0x5d0c3,45,47),(0xb1681,45,49),(0x1149e9,45,51),(0x7126f,46,51),(0x416aa,46,53),(0xeeb7e,48,51),(0x2be3c,49,50),(0x9c12c,49,51),(0x5cede,49,53),(97586,50,52),(0xd7c31,50,53),(0xcc150,51,51),(0x18969,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3673,![2,-4,-1,-1,-3,1,0,3,1,2,3,-4,-4]),(347,![23,-38,-7,-9,-28,14,-2,35,14,24,30,-40,-38]),(3177,![0,1,2,-2,0,0,3,-4,0,-1,4,-2,-2]),(674,![3,0,-8,35,6,-19,-14,-10,-25,11,-11,40,34]),(36553,![1,-2,-3,4,0,0,3,3,0,-1,0,-1,-1]),(25222,![1,0,-3,2,0,1,1,3,1,2,2,-4,-4]),(16,![6,-4,-33,22,-2,14,8,30,14,24,22,-40,-40]),(77117,![4,2,1,-1,-3,-3,1,0,-3,2,3,0,0])]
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
theorem conclusion : AffineWireTree.Solves t1221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1221

namespace W113Vega13.C08.N1225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3639c933b07fdf093e,0x110010000211,[.raw 2 0x35f7ff5 12 0x135020131012f012c020608]⟩,⟨2,0x19e65cd26172cd738a4,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x5b8fc745e38de80472,0x1110010000211,[.raw 2 0x15f7ff5 14 0x135020c040136012f012c020608]⟩,⟨2,0xf1d351e08c0226a242,0x210010000111,[.raw 2 0x3df7fd5 8 0x135020132020604]⟩,⟨2,0xaad4bcbdebd05632fc,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0xd7d375de8f72edd54e,0x1201101111000,[.raw 2 0x1f5d57f 8 0x132020604013502]⟩,⟨2,0x10042430f62d3440e0a,0x1000110121100,[.raw 2 0x1fd775f 12 0x1310207040138012f012c06]⟩,⟨2,0xf780c35792097c68b4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x160d7765350ec630de,0x1021110100100,[.raw 2 0x1f577df 12 0x136012f0125060138020304]⟩,⟨2,0x6ad9e882e24f1ae6e0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x46457b1ac0bbf23490,0x120001010011,[.raw 2 0x37fddf5 12 0x138020136012f0125020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1225.length) := [(0x3328bcbe59e171896ec,3,16),(0x128f050bea0ee8ba688,3,22),(0x133c2e4ee01c06eeb03c,3,35),(0x618cc76c6041bb2d4e,3,40),(0x7169766058a0ee9350,3,43),(0x6ed7a65805954027144,3,53),(0x15b2ccf288bff56497c,12,17),(0x173889becee739b74ee,13,45),(0x1a8f88bcd54c839a512,14,50),(0xb92bd1d17ab007e9b0,16,54),(0x114409a3cd6f0f2623e,16,56),(0xa06dc180a72207eb0c,18,25),(0x1b7167fd3589c7437ec,18,44),(0x469d522496cd6fca3e,19,44),(0x36f9c33ce344218ff74,19,56),(0x12db6a5fa061fb0d40c,20,25),(0x8bd9ec6364e13a347c,20,44),(0x5185c9771a587b6d8b6,20,45),(0x185e4822fd505e129f2,20,54),(0x3bf88e941a7180fdf8,20,55),(0x1002802e6a32cd3edc,22,40),(0xcdef0116a4c64a7da2,22,51),(0x16681f755e36e386124,22,56),(0x2b77c8bff06cbe0ae0,23,25),(0x1507e8136a36dc7f4,23,40),(0x17ab8b2417f20490760,23,53),(0x5ef2c0d794464abaea,23,55),(0x15f19d35586f4394a4,24,24),(0xa16c3b34edad914fd8,24,25),(0x61368fcd53e9e5b9b28,24,45),(0x29fa393d341e5ceb0ca,24,54),(0x9712f81147b0218a08,24,55),(0x4fae4ca9d6f65098f0,25,29),(0x1a23f801d6a7924824,25,40),(0x101bf2c07140c1628a,25,42),(0x195853cfb28999e864,25,43),(0x190c8ab04009bd5c10e,25,47),(0x8ec045a1ecb2a33d8,25,49),(0x885af6fd1b01a58fe0,25,52),(0x26fc64d77e367b19494,25,54),(0x22ef4f1d4b6d510fe,26,50),(0x1765f869d5a1335472,29,37),(0x254a744906b6440d52,29,40),(0x548701aa49677329a8a,29,44),(0x3b0632d4405129d531a,29,45),(0x391ab744449e96d6ab0,30,36),(0x50176fd85d9c7dba3c,31,31),(0x3c1490ce76d890eca60,31,36),(0x222436ae0f2b9bc99d6,33,56),(0xd760c595043be72ca,36,42),(0x1d1348b5bebf69b7668,36,44),(0xd592bab180d40ec355e,36,53),(0x2cb294253ed5af4c7a0,37,52),(0xec20fe36aefc5fd5a,38,52),(0x58827f2873f661be0c,38,54),(0x29d32669577283a6a,40,40),(0x1c18690edd292acdaf,40,47),(0x39fd1b630732992737,40,53),(0x44270d73a517054846,40,54),(0x1fdccd9e9326f56893,41,54),(0xf7d7a3f1eecff940b,42,44),(0x92bcd29abed4e947d3,43,51),(0x1d1787129f4cb854d4,43,56),(0x13d20968b83d145bde0,44,47),(0x7dae3beceb7e0b72681,44,49),(0x213fd711ebb20d2258e,45,45),(0xe9ff38f98d3afb0d4f,45,51),(0x16bfb1305587875d9ff,45,52),(0x37377a80712fde846af,47,50),(0x787c3697338a4314d66,47,55),(0xf219a49cacd4d748cf5,49,50),(0x904b4f828b81dbf983,49,54),(0x320689fe5efda9a2500,49,56),(0x3907ff90f11d8cda1c1,50,50),(0x3c2888e8cac8c55c4b6,50,52),(0x2aec8d46b8cf06e09c9,51,54),(0x41f5b54f1dfb833638e,52,52),(0x3ff25f745a482e042a5,52,55),(0x13d20968b83d145bde0,54,54),(0x8f28e27c9afad6c29d3,54,55),(0xcb65ff7282f40716e5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1225

namespace W113Vega13.C08.N1226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x177adc91,0x110010000211,[.raw 2 0x35f7ff5 12 0x135020131012f012c020608]⟩,⟨2,0x57167e3,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x338dd2,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x225f01b,0x210010000111,[.raw 2 0x3df7fd5 8 0x135020132020604]⟩,⟨2,0x6f63218,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x2e420f2,0x1201101111000,[.raw 2 0x1f5d57f 8 0x132020604013502]⟩,⟨2,0xfca7018,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2b0447e,0x100121100,[.raw 2 0x3fdf75f 26 0x136020329012802261e210a1e1e1a0a140a12140e7a0d02ca15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1226.length) := [(0x391b2,0,0),(0x72b37,0,1),(0x72a23,0,2),(0x72887,0,3),(0x72b5d,0,4),(0x728be,0,5),(0x728cc,0,6),(0x725b7,0,7),(0x727e2,0,8),(0x727b9,0,9),(0x727e0,0,10),(0x72791,0,11),(0x72a8a,0,12),(0x3937b,1,1),(0x72600,1,2),(0x727fa,1,3),(0x72a0a,1,4),(0x72898,1,5),(0x72a59,1,6),(0x72a2a,1,7),(0x728cd,1,8),(0x72574,1,9),(0x72af0,1,10),(0x72663,1,11),(0x7257d,1,12),(0x39246,2,2),(0x72801,2,3),(0x72b9a,2,4),(0x7292a,2,5),(0x7293f,2,6),(0x726b3,2,7),(0x7279f,2,8),(0x724da,2,9),(0x72c96,2,10),(0x72a0c,2,11),(0x725fd,2,12),(0x39468,3,3),(0x72825,3,4),(0x728a6,3,5),(0x72873,3,6),(0x72887,3,7),(0x728a9,3,8),(0x7287a,3,9),(0x2e85dc2,3,10),(0x728ac,3,11),(0x72889,3,12),(0xfec56cb,3,13),(0x4b97d2db,3,15),(0x21db6cb9,3,29),(0x8332378,3,32),(0x20bdc63,3,38),(0x781c117,3,40),(0x15db76,3,41),(0x10d11da,3,43),(0x16ca8d07,3,55),(0x39208,4,4),(0x726b9,4,5),(0x7272b,4,6),(0x72bc4,4,7),(0x7295b,4,8),(0x72966,4,9),(0x72581,4,10),(0x726be,4,11),(0x72779,4,12),(0x39429,5,5),(0x727b8,5,6),(0x72994,5,7),(0x728b0,5,8),(0x72c17,5,9),(0x72597,5,10),(0x7281d,5,11),(0x72a28,5,12),(0x3951d,6,6),(0x72927,6,7),(0x72980,6,8),(0x7277f,6,9),(0x726a4,6,10),(0x7286f,6,11),(0x72988,6,12),(0x1be32592,6,25),(0x97c5606e,6,50),(0x4d602c6a,6,51),(0x3925b,7,7),(0x726fe,7,8),(0x72784,7,9),(0x7281b,7,10),(0x72a5c,7,11),(0x72c07,7,12),(0x39432,8,8),(0x72515,8,9),(0x72a8a,8,10),(0x729cc,8,11),(0x727fc,8,12),(0x3953b,9,9),(0x72b4f,9,10),(0x72a76,9,11),(0x7299d,9,12),(0x391a0,10,10),(0x7298d,10,11),(0x72adc,10,12),(0x3936a,11,11),(0x725f3,11,12),(0x392f5,12,12),(0x335bb73,12,44),(0x224039,13,18),(0x674d2,13,20),(0x339a96e8,13,36),(0x2d2b193b,13,45),(0x135f9845,13,54),(0x8b83b81,13,56),(0x16bb282,20,25),(0x29df96,20,38),(0x10299ebb,20,45),(0x16d93d47,21,51),(0x7afb6,22,40),(0xfe8af75,22,55),(0xa4bd3d,23,25),(0xb464486,23,51),(0xf2dc54d,23,55),(0xe1e14c0,24,45),(0x65c6ba0,25,25),(0x14655f3c,25,29),(0x170fe79,25,40),(0xd60b70e,25,45),(0x20018366,25,47),(0x27f19b1e,25,49),(0xe106436,25,54),(0x1115080,29,38),(0x10057a6,29,40),(0x4bbd23a7,29,51),(0x2366383b,29,53),(0x362969c,29,54),(0x34ccb7b3,31,45),(0x29cf934,33,45),(0xf7489e,35,40),(0x2367dc5,36,43),(0x669b1916,36,53),(0x49cebd39,36,54),(0x1109241,38,54),(0xb06b50,38,56),(0x414d0,40,43),(0xf98da3,40,47),(0x66209b,40,50),(0x702d4a,40,53),(0x2fb28a7,40,54),(0x5a506f,43,50),(0x29df9bdc,44,47),(0x70b30b49,44,49),(0xe2c1c8f,44,56),(0x3f2f4c73,45,45),(0x509b2c0f,45,47),(0x1a81789f,45,49),(0x54f5ac1,45,52),(0x79292022,45,54),(0x3119636d,47,51),(0x3374d513,49,50),(0x1280de5f,49,51),(0xcb47a53,49,54),(0x7aab885f,49,55),(0x11a4c95,50,56),(0x23989d92,51,54),(0x30ab2660,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa3a29,![17,-35,-7,0,-18,11,7,40,8,10,24,-30,-39]),(0x5c7712f,![3,0,0,0,0,-1,-4,0,-1,-1,0,0,0]),(0x183a45,![33,-2,-4,0,5,-10,-40,0,-13,-9,-3,2,-4]),(53152,![15,22,1,0,5,-16,21,6,13,-40,-1,-11,-9]),(8651,![5,15,36,0,-27,-26,-8,18,22,28,-40,-15,2]),(0x4e8e1,![40,-1,1,0,-35,-1,-30,7,-3,3,-23,25,18]),(0xd96317,![4,-1,-2,0,-1,-1,1,3,0,-3,3,-1,-3]),(0x40166,![40,-5,-17,0,-7,-9,12,29,-1,-30,32,-14,-30]),(0x8e954,![15,-6,-40,0,18,33,16,23,-25,23,-17,-25,30]),(0x27e339,![40,4,-5,0,-23,-7,-5,20,-3,-14,-2,5,-11]),(0x4d0683c,![2,2,-2,0,1,-1,-3,-3,-4,1,3,3,2])]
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
theorem conclusion : AffineWireTree.Solves t1226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1226

namespace W113Vega13.C08.N1227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc79013fc25c7650ddb2,0x1001101111002,[.raw 2 0x1f5d57f 30 0x5537053605342d31052f012a1424081f141d16170a140c12018c19013502]⟩,⟨2,0x4b28834ee36bf99a4df2,0x1201101111000,[.raw 2 0x1f5d57f 8 0x132020604013502]⟩,⟨2,0x47a36aa69a39f04dac72,0x110010000112,[.raw 2 0x35f7fd7 30 0x135025537053605342d31052f012a1424081f141d16170a140c12018c19]⟩,⟨2,0xaed308437ca5cfbfdd2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x95bf9e1e90b1be68660,0x100101111200,[.raw 2 0x37dd57f 10 0x1310130012c06012f02]⟩,⟨2,0x5d882901621f9efa37c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x25a48a4107e5da5923f8,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1b555523897ef9ce21ac,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x182815faddd4fd0afae,0x110110200100,[.raw 2 0x35d7fdf 12 0x13601350125060137020104]⟩,⟨2,0x454a3be5d26b670be478,0x110110002110,[.raw 2 0x35d7fd7 6 0x13302013702]⟩,⟨2,0x1dad87e1b48fd236a466,0x110110200110,[.raw 2 0x35d7fd7 19 0xf360f3505340a25021d041904100f0f013702]⟩,⟨2,0x5c626b31faf4a3fd983e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xdd2a054d78532da9bc,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x13702013302]⟩,⟨2,0xa218996990484641334,0x100101111002,[.raw 2 0x37dd57f 12 0x1370135012c022408012f02]⟩,⟨2,0x585c727e4135e8e5ffe2,0x100121100,[.raw 2 0x3fdf75f 22 0x13602012902260a210a1f0a1a0a160a13420d01a511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1227.length) := [(0x40b38a28943df4666634,3,43),(0x15068885e257010ab0b8,6,40),(0x461baba026f3b1dcfa4,12,16),(0x853f9a13d6fd751bfd98,12,19),(0x615b8b3db5d94429f76c,13,29),(0x1cdec17f9e6c733f3f936,13,45),(0x3d30f20533826c211a06,13,51),(0xb74a573c963c11308d0,16,45),(0x16ba943448bb332a663a,19,49),(0x73024be622312aed268,20,25),(0x16ec7eac21f49dab57eda,20,45),(0x77b66a8ceacee351c418,20,54),(0x1631a7634d3f377791f54,21,54),(0xf2d68f1cc8196aa996c6,23,54),(0x31120f4e514539836ccc,25,25),(0x3cde7e599bb7cff7770c,25,29),(0x32645e67248ac3a3e598,25,37),(0x856babfe682dd08df7e,25,38),(0x55831b624438669425e,25,40),(0x72cef92abaea5e80bb6e,25,45),(0x373bbf39281ff06c304c,25,47),(0x36bc6b7b45734e1def3a,26,45),(0x281ab38ad39da1969e8c,27,37),(0x238c2ae68cdf827c180,27,40),(0x98dd9dc15df49675792,27,47),(0x3fe6dceed5882f07150,28,54),(0xbcc6f0b4a7296740a40,29,32),(0x1902c1077ffa7d14052,29,38),(0x16d9b25464effd9991e,29,40),(0x1f020e58a1d213f8392,29,41),(0x53553d33aec601df8,29,43),(0xb2630b1e5af2ac88cd02,29,44),(0xc568d7612108296ad6dc,29,51),(0x6db835b40cc9fa5ccb42,29,53),(0x25d0cd69796edf3f954a,29,54),(0x82fc4ab6fd632db71448,30,36),(0x4500b8ba085125da404e,30,47),(0x4b2abc95e142bb757bbc,30,54),(0x8b8ee1f2592d69211e,31,40),(0x33541e24e9ce58a322c8,32,50),(0x156758c9f7cb5c1df153c,32,51),(0xd9504ddbe11cd89f94c4,32,54),(0x1037659b5ebcb22932fc,33,36),(0x6be1b188b2dd4e7263fa,33,45),(0x3b7ac55a1d2617b4cea6,33,50),(0x4e2ed3bb93de2d1c0c7c,33,51),(0x4941e759378ae703b93c,33,54),(0x18ef3508f6deee672cb52,35,49),(0x22e7604f6ffd2ea0ac8a,36,43),(0x6bebce2f07e7b0a8445a,37,52),(0x21fbb20d190aa64ddfe,38,39),(0xbbe2fb78da29fa159c,38,44),(0xd63891143caa209fcc5,38,52),(0xbaab5272da4f71109ca,38,54),(0x1472ba5894245c4dc01b,38,55),(0x10e09c8fabb5e0b15ca1,39,40),(0x85300b27a90130f06e7e,39,47),(0x11c00dbaee5709cc096,40,40),(0xe1029296dce92b2611b,40,47),(0x28cfda24154945067df,40,52),(0x1ad744811720e6e99415,40,55),(0xc20c266933dbe6d139f,41,54),(0x14ceec1cd9a473ddf5cb,42,52),(0xe543bbe75641e4a70b4,42,55),(0x53bc8cc8570ef5166a0,43,45),(0x337586ddafb6e9fbd8a,43,51),(0x73d0b2d4630b62b0350,43,54),(0xac45bd59c76628cae07c,44,47),(0x1578084612481919cf559,44,49),(0x20819a68ee49f13c937f,45,50),(0x315aaf48cab20761e28ba,45,51),(0xd4ad788a1bf09ad3dd68,47,53),(0x25402946d159fff5792de,49,50),(0x226fe38438ac988c82a51,49,53),(0x17e841daf9410fc66b2f1,50,50),(0x1208ffc65794d6ac5b644,50,55),(0xd3e59544d2b453b3dc4c,52,53)]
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
theorem conclusion : AffineWireTree.Solves t1227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1227

namespace W113Vega13.C08.N1231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xf330ca4727d447e0,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201310209020606]⟩,⟨2,0x86d934e739e4f20b8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xd042481a887e4840,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x5b0d27cd1078bea9c,0x210010000111,[.raw 2 0x3df7fd5 8 0x135020132020604]⟩,⟨2,0x537d5c2ca05d17744,0x210010001111,[.raw 2 0x3df7f55 12 0x13502030401370136012c06]⟩,⟨2,0x15921010c5a2d8920,0x1000100111200,[.raw 2 0x1fdf57f 33 0x131027d39019635019634193001962c062b01260a1b3c190a1632153c0e02c519]⟩,⟨2,0xaf12f5add3cec30c,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x55f1665963054e9c,0x1000100121100,[.raw 2 0x1fdf75f 31 0x1310201af394b357d344b2c082b032664231e1e321d64191e16500d02c519]⟩,⟨2,0x5049757831fc2776c,0x110120001100,[.raw 2 0x35dff5f 26 0x13902012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x75580a977269730,0x110121001100,[.raw 2 0x35ddf5f 24 0x139020604019635019632062b01290a1a78193c1402c50f]⟩,⟨2,0x6e16ad95b3c853f4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x5894909ae33f0743c,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13102013602]⟩,⟨2,0x42dd935282f92cc4,0x1001020110011,[.raw 2 0x1f7f5f5 24 0x19635019632062b01290a1a78193c1402c50f0139020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1231.length) := [(0x2224241518ef1a7e8,1,33),(0x5fbc3922be0f6a794,3,38),(0x15ab84f378d5502a8,3,40),(0x25f7fa8a5b2c65188,3,42),(0x21850ec8f2ef7e4f4,3,43),(0x1e69dc66f050bbc8d8,13,45),(0x252a304900ff1c444,13,51),(0x701048ed2d75ff240,13,52),(0x29daa0ca0714cee34,16,52),(0x48b662e482d8cedb4,16,55),(0x2c28e7b35e1591088,18,18),(0x89a5c7e83eb401040,19,55),(0x7d3057dbe6856f110,20,39),(0x85923578323002558,20,45),(0x4089ae67d400ca01c,20,52),(0x14d40449f9391da326,20,57),(0x9b7af425ae9d09e30,21,25),(0x8ccf676b209bdca24,21,39),(0x376abe94c36bee36c,21,44),(0xaea21a094b445c888,21,57),(0x115504343bb70cfd0,22,35),(0xb17b0c544f00850,22,40),(0x7a915f06641818b8,22,57),(0x109f0c290768ec3e8,23,57),(0x626685de7ed3fdf14,24,45),(0x65da33680e2c3514,24,56),(0x1d1e64f60a9f876f0,25,25),(0xb57a4e09aaf0bbf58,25,29),(0x6e0ad458dd260b00,25,39),(0x306e1ef4a2a209e08,25,43),(0x1d4608be8d04fac9ac,25,45),(0x9272d3eaa7d959818,25,47),(0xcbfd0f2d181175614,25,56),(0x48cbfc671a8ed2958,25,57),(0xb717109618442f90,26,29),(0x516c98bd21df9b04,26,55),(0x32db9142ea92798d8,27,57),(0x347c2b9facf09a6c8,29,30),(0x22c3b8b534c49950,29,31),(0x73a13c1de7e99868,29,33),(0x1e19e65406afae144,29,43),(0x6f6ba1111895b64f0,29,49),(0x1e0d98b061eff5a80,29,51),(0x6d146265fe33c65cc,29,52),(0x2fdf8d59da01991e8,30,55),(0x49bd11f3c0c649244,30,56),(0x101918e87c1a906fc6,30,57),(0xb193d5be65cd1a1c8,31,57),(0x119193ffa0ae361778,33,45),(0x48011b1a41312bdf4,33,52),(0x184a09378240dc5cc,35,40),(0x2358bc0403ef3c6ac,36,43),(0x32792787ee79de90,38,39),(0x17ebbe6e4cd6de492,38,52),(0x3e299a0abd57cf712,39,39),(0xc3f2e8446ee4483a,39,43),(0x1ba2a20485a54696b6,39,45),(0xea139e3cbcdff099f,39,57),(0x19eab363f5c33e70,40,43),(0x52338cf2fa5183ee,40,44),(0x1a03cfc2370b4e858,41,52),(0x10118f1d341e50a8,41,56),(0xd8ec61b0bd34e1fe,41,57),(0x192a02c8aa3d7864,42,57),(0xb51be4b6d9a10342,43,44),(0x275cfc74870aac3ce,43,45),(0x15edb35a69d759dba,43,50),(0x1d47fbdcf36ec478,43,54),(0xba66aefecd783cf4,43,56),(0x7ee9cc6c75af9eff9,43,57),(0x3e299a0abd57cf712,44,47),(0xd4740e10665a7e7d4,44,56),(0xc110fd13bb09afb8e,45,45),(0xa33778ebf51ed234a,45,51),(0xf39a73c512dbb1ad4,46,55),(0xddfcd0a7bb833ce32,49,52),(0xaa14990df35ee3992,49,55),(0x2221fe8c96558a9cf0,53,54)]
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
theorem conclusion : AffineWireTree.Solves t1231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1231

namespace W113Vega13.C08.N1232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x24ebf,0x110010000211,[.raw 2 0x35f7ff5 19 0x135021939193819341931012b01263209320f]⟩,⟨2,0x349af,0x210010000111,[.raw 2 0x3df7fd5 8 0x135020132020604]⟩,⟨2,73471,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,41193,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,8021,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x1c2e6,0x110110001120,[.raw 2 0x35d7f5f 6 0x13302013902]⟩,⟨2,0x3f77b,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,64266,0x200100111100,[.raw 2 0x3fdf55f 6 0x12e02013602]⟩,⟨2,67011,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13102013602]⟩,⟨2,3943,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1232.length) := [(6155,0,0),(11234,0,1),(11877,0,2),(11521,0,3),(10575,0,4),(10966,0,5),(10773,0,6),(11419,0,7),(11459,0,8),(12005,0,9),(11141,0,10),(12584,0,11),(11110,0,12),(5860,1,1),(11281,1,2),(11529,1,3),(12613,1,4),(11532,1,5),(11777,1,6),(11147,1,7),(11615,1,8),(11103,1,9),(11719,1,10),(10922,1,11),(11362,1,12),(5934,2,2),(11393,2,3),(11194,2,4),(11918,2,5),(11533,2,6),(12154,2,7),(11047,2,8),(10932,2,9),(11168,2,10),(10753,2,11),(12137,2,12),(5743,3,3),(11427,3,4),(11561,3,5),(11566,3,6),(11542,3,7),(11496,3,8),(11536,3,9),(11493,3,10),(11522,3,11),(11553,3,12),(0x99857,3,32),(0x13ae54,3,37),(27732,3,38),(0x2c9de,3,40),(0x36a76,3,50),(0x18b945,3,53),(6409,4,4),(10963,4,5),(11678,4,6),(10148,4,7),(11848,4,8),(12040,4,9),(12164,4,10),(11637,4,11),(10553,4,12),(0x17fc7c,4,45),(6034,5,5),(11787,5,6),(12259,5,7),(11484,5,8),(10881,5,9),(11508,5,10),(10797,5,11),(12160,5,12),(5939,6,6),(11712,6,7),(11723,6,8),(11046,6,9),(11781,6,10),(10970,6,11),(11743,6,12),(0x18907,6,25),(6387,7,7),(11106,7,8),(11110,7,9),(11160,7,10),(10865,7,11),(12625,7,12),(5724,8,8),(12094,8,9),(11597,8,10),(11712,8,11),(11369,8,12),(5768,9,9),(11716,9,10),(12337,9,11),(10609,9,12),(5887,10,10),(11345,10,11),(11299,10,12),(0xed819,10,51),(6519,11,11),(10772,11,12),(6285,12,12),(0x5a589,13,52),(97552,13,57),(391,20,43),(0x49d7a,20,51),(87186,20,53),(75341,22,51),(0x1aed0,24,29),(0x449ee,24,45),(0x3608b,24,56),(43331,25,25),(40461,25,35),(10835,25,40),(18491,25,43),(0x5b3c6,25,45),(0x5e249,25,47),(0x1d499,25,55),(85840,25,56),(12091,29,43),(0x5142e,29,45),(0x694a1,29,51),(0x9952e,29,53),(85000,29,56),(0x1fa24,32,39),(64668,32,56),(0x74961,35,50),(1975,36,43),(11607,38,39),(4061,38,44),(9501,38,52),(1102,38,56),(6972,38,57),(9344,39,40),(80265,39,45),(0x3eebd,39,51),(0x8a213,39,56),(2510,40,43),(5791,40,53),(21069,43,44),(41082,43,45),(18369,43,50),(0x23ccd,43,51),(4070,43,56),(0x23f36,44,47),(0xd7a9b,44,52),(0x1843b3,44,55),(0x11302d,45,45),(0xead24,45,47),(0x94f4a,45,48),(0x15074a,45,51),(0xe2a5d,45,52),(0x49e67,45,53),(0x26a19,45,55),(0x10cd48,47,51),(0xfb8ba,49,50),(0x11a6d4,50,52),(0x35c9f,50,53),(0x910a7,51,52),(2333,51,55),(0xe4b23,51,56),(0x7a0f4,52,52),(0x8cc79,52,54),(0x2f477,52,55),(0xc9664,52,56),(0xb68ba,53,56),(0x80951,54,55),(0x6f1e6,55,55),(75498,55,56),(28947,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(963,![4,-24,-2,0,-4,10,-3,27,6,27,24,-34,-40]),(761,![40,-27,4,0,-36,-7,-21,15,-6,8,-18,29,2]),(234,![2,-4,9,0,5,-12,-17,7,22,-40,5,0,-16]),(233,![15,-1,-30,0,36,-27,-10,-40,13,28,9,37,-39])]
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
theorem conclusion : AffineWireTree.Solves t1232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1232

namespace W113Vega13.C08.N1233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1e5cc,0x210010000111,[.raw 2 0x3df7fd5 10 0x1350201360131012c06]⟩,⟨2,0x5b67e,0x110010000211,[.raw 2 0x35f7ff5 12 0x135020131012f012c020608]⟩,⟨2,23356,0x1201101111000,[.raw 2 0x1f5d57f 10 0x1360131012c06013502]⟩,⟨2,0x36efc,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,18587,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1310201380207020606]⟩,⟨2,0x1e045,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1b2de,0x1000110121100,[.raw 2 0x1fd775f 10 0x1310207040138020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1233.length) := [(1191,0,0),(3726,0,1),(3761,0,2),(2312,0,3),(2189,0,4),(1851,0,5),(3529,0,6),(3039,0,7),(3348,0,8),(1266,0,9),(1508,0,10),(2330,0,11),(3210,0,12),(1251,1,1),(2837,1,2),(1826,1,3),(2797,1,4),(2087,1,5),(1967,1,6),(1823,1,7),(2432,1,8),(2484,1,9),(2110,1,10),(2920,1,11),(3288,1,12),(922,2,2),(3045,2,3),(3543,2,4),(2166,2,5),(1976,2,6),(1466,2,7),(1433,2,8),(2504,2,9),(3310,2,10),(3325,2,11),(2505,2,12),(1120,3,3),(2166,3,4),(2712,3,5),(2409,3,6),(3949,3,7),(3768,3,8),(2385,3,9),(2238,3,10),(1945,3,11),(2240,3,12),(0xde1fd,3,13),(0x2dc8d8,3,35),(0x1a8bfd,3,37),(28945,3,38),(18438,3,40),(0x260a4,3,53),(0x41459,3,55),(1447,4,4),(2514,4,5),(1892,4,6),(2734,4,7),(2458,4,8),(2923,4,9),(2624,4,10),(1560,4,11),(1789,4,12),(1721,5,5),(2752,5,6),(2700,5,7),(2811,5,8),(3385,5,9),(2869,5,10),(2637,5,11),(2475,5,12),(882,6,6),(3640,6,7),(2665,6,8),(2669,6,9),(2749,6,10),(2997,6,11),(2507,6,12),(0x365369,6,45),(0xaa845,6,50),(0x1bdc88,6,51),(0x1218a0,6,56),(2666,7,7),(3701,7,8),(1641,7,9),(2779,7,10),(1929,7,11),(1189,7,12),(1237,8,8),(2151,8,9),(3087,8,10),(2974,8,11),(1970,8,12),(2052,9,9),(3219,9,10),(2703,9,11),(2688,9,12),(1234,10,10),(1919,10,11),(2614,10,12),(1595,11,11),(4002,11,12),(2106,12,12),(31520,12,25),(0x1ed33,13,39),(0x645cc,13,49),(46072,15,25),(0x1eb77,20,51),(0x32c9a,20,53),(29693,21,25),(0x39f10,21,51),(47066,22,25),(0x56879,22,51),(54174,23,25),(58553,23,53),(0x7ca00,24,45),(0x3e9ca,24,55),(0x25cc1,25,29),(22739,25,33),(6980,25,40),(2420,25,41),(32,25,43),(0x3fc2c,25,45),(0x4ef63,25,47),(0x230c9,25,55),(0x66b22,29,51),(0x2f753,29,53),(12750,29,56),(0x3e541,31,45),(0x268eb,33,45),(0xdeb46,35,36),(12162,35,40),(0x250d6,35,54),(35954,36,43),(0x1bc933,36,53),(0x32c9a,37,52),(5529,38,49),(33988,39,40),(0xaefb2,39,45),(29436,39,54),(56648,39,56),(1493,40,43),(51175,40,52),(2456,43,44),(26367,43,45),(17156,43,50),(0x1a382,43,51),(0xa3691,44,47),(0x2d4f58,44,49),(0x7745a,44,52),(0x74926,45,45),(0x18fb1f,45,47),(0x52396,45,49),(0x12c86b,45,51),(57306,45,52),(0xbbf85,45,55),(0x8645d,47,51),(0x1f0d9b,49,51),(0x6d16d,49,55),(0x2d480,50,52),(0x20ee9d,51,52),(0x55c47,52,54),(0x68e48,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(414,![3,34,2,0,-3,-8,2,-35,-1,-18,-22,32,40]),(75807,![4,1,-2,0,0,-1,-1,2,1,-4,0,0,-2]),(233,![15,-24,6,0,-22,4,8,40,21,-1,-6,-23,-23]),(106,![3,1,17,0,-10,-15,-6,-15,-8,10,-21,18,40]),(1618,![40,7,-26,4,6,-8,-36,-14,-32,-7,28,18,-2]),(592,![34,-8,5,2,-19,-21,0,40,11,-21,-14,-2,-1]),(11,![30,-1,-1,-14,-32,1,-6,-19,-10,-16,-8,32,40]),(126,![22,-14,-12,6,-21,5,9,40,23,-23,-8,-5,-13]),(16,![40,8,-17,16,33,-23,-25,-4,-25,-30,21,-5,-13]),(56333,![1,2,1,-2,-1,-1,-1,-4,-2,0,0,3,4]),(371,![9,19,7,-16,-7,-13,-14,-40,-23,3,1,28,38]),(1737,![40,-14,-5,-5,-14,-12,-31,24,-9,-8,-1,6,-5]),(138,![16,13,-27,40,20,-2,11,-11,-29,-6,23,9,-16])]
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
theorem conclusion : AffineWireTree.Solves t1233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1233

namespace W113Vega13.C08.N1235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x676852ecf32e7eceeb40,0x210010001110,[.raw 2 0x3df7f57 19 0x13802032b022a012919250a13141214117d0f]⟩,⟨2,0x2d5b85e3950cedca5fb8,0x110020001110,[.raw 2 0x35fff57 28 0x138021931062b092a0129062664240a1f1e1d3c191e185a1702f717]⟩,⟨2,0x5e139349ddcb7ead89fc,0x210010000111,[.raw 2 0x3df7fd5 10 0x1350201360131012c06]⟩,⟨2,0x2b24f223a8acc927d164,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x12d934dadf2dd9e08102,0x110010001210,[.raw 2 0x35f7f77 17 0x138021931192f192c012b012a3206190d]⟩,⟨2,0x6b414b64b391ddfff4e,0x100101111200,[.raw 2 0x37dd57f 10 0x1310130012c06012f02]⟩,⟨2,0x2871ef56ed5ed4590186,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x79f0aaf144cd9c97e162,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2ac72e6be65120a08f64,0x1000100112100,[.raw 2 0x1fdf5df 6 0x13102013702]⟩,⟨2,0x5a36f71a2b7ff23eb684,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13102013602]⟩,⟨2,0x13030ec35b2c322ba664,0x110011001210,[.raw 2 0x35f5f77 17 0x1380206041931192f192c012b012a190b]⟩,⟨2,0x4c293c6f5f8e3b2ad1d2,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x22f915bf5bfa18bdc73e,0x200100111100,[.raw 2 0x3fdf55f 6 0x12e02013602]⟩,⟨2,0x315f219de40ac6bcacb4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x107f30b762f4d713bfe,0x1001121110001,[.raw 2 0x1f5d5fd 28 0x1931062b092a0129062664240a1f1e1d3c191e185a1702f717013802]⟩,⟨2,0x2cf3fa2f9431be5fd9c,0x1001100110201,[.raw 2 0x1f5f5fd 17 0x1931192f192c012b012a190b0138020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1235.length) := [(0x9d804d7176a95fbc0cda,3,38),(0x1d3b5ff5c7e95152904e,6,41),(0x2ad4ffc77c9bdd58c98a,6,42),(0x9c02489001372bae5cb0,13,45),(0x790cef78a1a715534700,13,56),(0x16fdb89f0a2b0aac98c8,14,18),(0x30e65c09a6251e2e6f4c,14,45),(0x3418be7ed6f5e6e6ffcc,14,52),(0x84cc89f9228547960b54,14,54),(0x556751b6b73c8919ca0c,14,55),(0x16820b034b139d6e2c86,15,49),(0x16820b034b139d6e2c86,16,52),(0x732dd8541749a91a4500,16,56),(0x407180a0e905b0d38430,17,29),(0x1d2481ddb27a25919bee,17,52),(0x94a6c7690da387853550,18,18),(0x38c7fa88f95417e703e0,18,29),(0x1de3c594c6f6af56e16a8,19,49),(0x5ac3e5675e1875188164,20,21),(0x15e5cc64ab1a53f23d8,20,30),(0x2f5549f4e14530ce2574,20,32),(0x113b19ef3bc25df77ffc8,20,39),(0x78be2992e5e2037b7b2,20,43),(0xb2ffe37ffbb09896b922,20,45),(0xbde70d8423f61b81aa1c,20,56),(0x2eb49b560d27cc6cb56c,21,25),(0x25de3d56d5f17fe5d06,21,40),(0x20f7bff9f4a03e8c9290,21,55),(0x139ce2cd64a5fd2bcf6,22,40),(0x725c22d5df2cc4f3291e,22,47),(0xc420dc05ee7be3b619c,23,32),(0x970fc2b7e7f969cb6ee0,23,39),(0x1e005dc76ebbeb898f4c,25,27),(0xb8b8e9f40f4468f8578,25,29),(0x92d141aff69ede39584,25,31),(0x17b0483297739408bd06,25,41),(0x4f858bfabc4d1f75ed2,25,43),(0x5aa8eb87c3d9433a1be4,25,47),(0xabaeb438c9514224bd60,26,36),(0x5bb2db97c9d0a6a8d1e,26,45),(0x22cd522e21066f2ff4a2,26,49),(0x1af3221e8556cba43bf2,26,56),(0x3941e3399023c39eb5ec,29,30),(0xb16dd3c3207a2a2a12,29,40),(0x167cd57cbf4d2c76ea44,29,41),(0x1c1648ac2d3cec7e412,29,42),(0x867a6ec25b026c16a58,29,43),(0x1a51a98e8030685d191e4,30,36),(0x40d82e1a6cbd9b7fe154,30,47),(0xc420dc05ee7be3b619c,31,31),(0x17cd9c5f9fdc04cae714,33,33),(0x10c373f6b6e2ba177ef32,33,56),(0x216b7f390cc1b46e9ba6,36,38),(0x1089d6797bf6e42852d0,36,41),(0xc7423de7c8698b0ebea,36,42),(0x38c41eb848f5e53684ca,36,43),(0x14c9908c7cd48096fe89,38,39),(0x4a9ff26c57f3f1db476,38,45),(0x437d4868025cfc95098,38,52),(0x6fa23728001b32cf99,38,55),(0x10b46aa2b3743070cd187,39,39),(0xdde7eb18c879de43fb3,39,40),(0x2058d6175a10ad32b990,39,43),(0x27565b0b872eb94dc2d,40,43),(0x113f61e038a82917afab,40,44),(0xae2d351cdb68998b7ad,40,55),(0x13866ecfa04bfe0368d6,41,47),(0x38350a111007e2ae8855,41,49),(0x13b36e639a65ae65ac10,41,52),(0x4545ad4bc9677783dca5,41,56),(0xc2bbeb132e88b414cdd,42,52),(0x164f05d808173a335b,43,43),(0x16d18a712af522f4e036,43,45),(0xb221cddd4a8d0d452c7,43,50),(0x250796931e235441cd14,43,55)]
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
theorem conclusion : AffineWireTree.Solves t1235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1235

namespace W113Vega13.C08.N1236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x28706,0x110010000112,[.raw 2 0x35f7fd7 10 0x1350201380137013106]⟩,⟨2,0x1c2e6,0x110010000211,[.raw 2 0x35f7ff5 12 0x135020131012f012c020608]⟩,⟨2,0x1beed,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,80397,0x1000100121100,[.raw 2 0x1fdf75f 29 0x131021e371e3505341433012b02260a230420121d041a1419060d5019]⟩,⟨2,90210,0x110210001110,[.raw 2 0x35f7f57 6 0x13302013802]⟩,⟨2,70152,0x210010000111,[.raw 2 0x3df7fd5 10 0x1350201360131012c06]⟩,⟨2,69126,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x354df,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,17927,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,33534,0x1001201110001,[.raw 2 0x1f7d5fd 6 0x13802013302]⟩,⟨2,24838,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1236.length) := [(14447,0,0),(29521,0,1),(29477,0,2),(29232,0,3),(28769,0,4),(29243,0,5),(29755,0,6),(28570,0,7),(29111,0,8),(29258,0,9),(28760,0,10),(29425,0,11),(29346,0,12),(14584,1,1),(29248,1,2),(29131,1,3),(29132,1,4),(29136,1,5),(28968,1,6),(28717,1,7),(28912,1,8),(28825,1,9),(28787,1,10),(29618,1,11),(29303,1,12),(55884,1,47),(14188,2,2),(29757,2,3),(29474,2,4),(29687,2,5),(29147,2,6),(28637,2,7),(28559,2,8),(29058,2,9),(29054,2,10),(29483,2,11),(29167,2,12),(14231,3,3),(28717,3,4),(28656,3,5),(28654,3,6),(29578,3,7),(29356,3,8),(28911,3,9),(29013,3,10),(29166,3,11),(29244,3,12),(0x271d5,3,37),(34288,3,38),(40704,3,54),(14565,4,4),(28744,4,5),(29476,4,6),(29387,4,7),(29490,4,8),(29429,4,9),(29247,4,10),(28558,4,11),(28961,4,12),(14412,5,5),(28773,5,6),(29349,5,7),(29264,5,8),(28898,5,9),(28890,5,10),(29315,5,11),(29305,5,12),(14061,6,6),(29542,6,7),(28904,6,8),(28649,6,9),(29181,6,10),(29136,6,11),(28950,6,12),(14375,6,29),(10513,6,45),(0x3e29c,6,50),(0x22a9ed,6,51),(14716,7,7),(29485,7,8),(29562,7,9),(29676,7,10),(28401,7,11),(28746,7,12),(14528,8,8),(29183,8,9),(29583,8,10),(28738,8,11),(28825,8,12),(14505,9,9),(29395,9,10),(28818,9,11),(28888,9,12),(14810,10,10),(28373,10,11),(28796,10,12),(61835,10,55),(15158,11,11),(29811,11,12),(14735,12,12),(25887,13,25),(6801,13,43),(38442,13,45),(0x3f44d,13,52),(39090,21,51),(51698,24,29),(42252,24,39),(0x92e45,24,45),(25684,25,25),(63802,25,29),(0x466b3,25,36),(30712,25,37),(10646,25,38),(546,25,43),(0x54592,25,45),(0x454d5,25,47),(0x1a037,25,51),(3272,25,53),(2291,29,43),(0x4063d,29,44),(0xb818b,29,45),(14909,29,48),(0x7975f,29,51),(37027,32,49),(54980,33,45),(0x95f83,35,36),(6963,35,40),(0x6da98,35,47),(0x1096e7,35,54),(0x50a02,36,39),(0x18f61,36,43),(0x4461d,36,47),(0x39484,36,52),(0x523cb,36,53),(28987,37,52),(0x3dd82,37,55),(34894,38,39),(74621,38,49),(31516,38,52),(0xd3bfc,39,51),(1592,40,43),(74569,40,55),(1451,43,43),(13028,43,44),(80637,43,45),(32202,43,50),(33849,43,51),(73944,44,47),(0x200516,44,49),(0x1d3dba,45,45),(0x7b025,45,47),(0x109b7f,45,48),(0xf0e81,45,49),(0x17bf4d,45,51),(96695,45,52),(0x90bc7,47,51),(0x69a4f,47,55),(0x42a24,48,51),(0x9b2f5,49,50),(0x76e10,49,51),(0x8d051,49,53),(0x12e855,49,54),(0x331f9,50,52),(0x6c983,51,52),(0x16e4ee,52,53),(0x58006,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(478,![13,18,15,0,-20,7,1,-26,-14,-12,-29,40,22]),(968,![7,-18,-3,6,-8,11,10,35,20,2,-3,-40,-37]),(41223,![1,-4,2,1,-3,2,-2,-1,-1,1,1,2,-1]),(72,![18,0,-40,20,32,15,-21,-2,-26,-8,15,-2,-14]),(1359,![26,-1,16,-33,5,-25,-40,19,-3,-20,-3,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t1236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1236

namespace W113Vega13.C08.N1242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x665b3,0x110010000211,[.raw 2 0x35f7ff5 10 0x1360201310209020606]⟩,⟨2,41995,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,14146,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c020136020c04]⟩,⟨2,15354,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x1bb4e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x2a02e,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x25006,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,56382,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1340209040133020604]⟩,⟨2,15750,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1242.length) := [(7302,0,0),(15204,0,1),(14573,0,2),(14770,0,3),(14338,0,4),(14906,0,5),(14703,0,6),(15009,0,7),(14103,0,8),(15166,0,9),(14660,0,10),(15351,0,11),(14731,0,12),(7287,1,1),(14341,1,2),(14666,1,3),(14506,1,4),(14726,1,5),(15087,1,6),(15245,1,7),(15719,1,8),(15008,1,9),(14298,1,10),(13503,1,11),(14519,1,12),(0x1001d3,1,45),(0xa0e67,1,52),(7382,2,2),(14658,2,3),(14965,2,4),(14784,2,5),(14565,2,6),(14555,2,7),(14735,2,8),(14613,2,9),(15066,2,10),(14669,2,11),(14632,2,12),(7324,3,3),(14708,3,4),(14718,3,5),(14752,3,6),(14695,3,7),(14762,3,8),(14752,3,9),(14763,3,10),(14790,3,11),(14706,3,12),(12388,3,38),(0x24b11f,3,51),(0x198957,3,57),(7721,4,4),(14586,4,5),(14527,4,6),(13997,4,7),(14851,4,8),(14312,4,9),(15326,4,10),(14145,4,11),(14969,4,12),(7298,5,5),(14838,5,6),(14789,5,7),(14980,5,8),(14568,5,9),(14417,5,10),(14606,5,11),(14716,5,12),(7351,6,6),(14897,6,7),(14442,6,8),(15051,6,9),(14573,6,10),(14888,6,11),(14725,6,12),(0xa1beb,6,51),(0x9886e,6,56),(7628,7,7),(14153,7,8),(15095,7,9),(14104,7,10),(15765,7,11),(14707,7,12),(0x9571e,7,55),(6660,8,8),(15029,8,9),(14693,8,10),(16188,8,11),(15457,8,12),(7379,9,9),(13928,9,10),(14645,9,11),(14727,9,12),(0x309d31,9,45),(0x2d91d,9,50),(7400,10,10),(14963,10,11),(14960,10,12),(0xfb71d,10,44),(6590,11,11),(13449,11,12),(50675,11,55),(7391,12,12),(0x13b8f7,13,44),(0x1d28a,13,49),(0x1168dc,13,55),(0xa0765,13,56),(0x5b2ba,13,57),(73065,17,51),(86936,18,29),(24867,20,44),(0x2548a,21,45),(0x8a98b,21,51),(79706,23,29),(0x3a0fa,24,44),(56087,25,29),(0x3dca2,25,36),(99356,25,49),(0x28a5f,25,56),(0xe91ab,25,57),(2225,26,29),(55612,27,45),(6581,28,29),(49929,29,30),(52861,29,34),(0x21876,29,39),(6037,29,42),(0x1f966,29,44),(0xa7f19,29,51),(0xc484e,29,53),(0xd51a6,29,54),(0x46e14,30,55),(59021,31,51),(0x6e003,32,44),(42936,33,45),(0x29456,33,52),(0x500f5,35,52),(0xe9543,35,55),(24632,36,43),(37656,38,56),(0x3da1d,39,45),(0x1b5f1,39,52),(30100,40,53),(33309,40,55),(8562,42,51),(45079,43,44),(2535,43,45),(2328,43,49),(70195,43,50),(78506,43,52),(50906,43,56),(5576,43,57),(0x33899,44,45),(0x1f167c,44,49),(0x8cd33,44,51),(0x226bb2,45,49),(0x23289,45,56),(0x21c87,47,50),(0x493ff,47,52),(0x56b85,48,52),(0x39dbb6,49,51),(9566,50,54),(0xd3cd1,51,57),(0x1aeb7,52,53),(0x9020f,52,55),(0x109661,53,55),(0x246fea,54,55),(0x25926,56,56),(0xed580,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(269,![17,-27,5,0,1,-12,8,7,40,-19,-5,-37,-14]),(1200,![17,23,-15,0,-40,7,13,37,-7,30,-27,18,-12]),(861,![1,14,9,0,6,-10,4,-18,-19,-18,-23,40,21]),(1090,![11,-38,15,0,-13,-8,-8,13,-7,-22,13,32,-40])]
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
theorem conclusion : AffineWireTree.Solves t1242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1242

namespace W113Vega13.C08.N1243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7b819fe3afa7a9b9e7a,0x110010000211,[.raw 2 0x35f7ff5 10 0x1360201310209020606]⟩,⟨2,0x3cc7c9415c23505dcb2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020c04012c02]⟩,⟨2,0x57da90e0ffbc6f55ddc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x4b4a4b0a2cf96c2853c,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0xa6f2a719f7744e2a46c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x9c9de9416c288b5acdc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x1aa0454d97d7877d8f4,0x1101001020011,[.raw 2 0x177dff5 11 0x13902012b192701261907]⟩,⟨2,0x1cb67570cacee359110,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x700efe08c2c8c7de2aa,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1340209040133020604]⟩,⟨2,0x348204bfe3c9f8f4c6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x47381f4d139a9bdbc7e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1083c5dad5512f65e8e,0x110120001110,[.raw 2 0x35dff57 10 0x1330201340209020606]⟩,⟨2,0x1078235b50a635e7792,0x110121001110,[.raw 2 0x35ddf57 10 0x1330206040134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1243.length) := [(0x7b5fb3a6bbc3f06451e,3,40),(0xe7982334029bb967eec,6,25),(0x20edd9e2ddfcd8916d0,6,27),(0x247ce4a3c1ce0e9f930,6,40),(0x18bfbf23a0d4da5831c,9,20),(0x2e81dfa35e1cc242bce,9,40),(0x9f42b1d1d3f9a40904c,13,49),(0x4e0735758018f6450da,13,55),(0x83be7424498d36450a,13,56),(0x3e056dac8f7bc5a7926,16,45),(0xdafe3326058477e4d02,17,44),(0x25dfb814370f230eebc,18,25),(0x1fd73d2393c7446202e,18,44),(0x30fd991d39b774f16af4,18,51),(0xa604461a27a9542348,20,20),(0x1480631ad36824214a54,20,47),(0xbf9c23d27cd1ba097a8,20,55),(0xb7964496b538ab52f4,21,29),(0x22799f9f68edbfc3e9c,22,29),(0x2e8441915bb116718e2,22,55),(0x2bb82a653a244294692,24,49),(0x849322c5309890de338,24,55),(0xfd33e0c1aa129d92ab2,24,56),(0x1fb5c308839b8df87f8,25,28),(0xa0fad38ae630d06a86,25,40),(0x8e83d422f04b5d35d2,25,42),(0x7d2e3493a6266f2e612,26,45),(0xda5859bf432153315fc,26,55),(0x852947595ea24784fb6,26,56),(0x2673afc7d87b65cd65c,28,29),(0x7c3b996cb738dfad88,29,29),(0x741df81d070860a8f40,29,30),(0xc1f3533240abc34d68,29,31),(0x1666d6bff45a746f398,29,33),(0x2c4c937a982c14efe0c,29,35),(0x95203dda0bec20f2fe,29,43),(0x714bad16705ce749392,29,53),(0x24fbc4b68932cf29e60,31,31),(0x3325ab54003b9ecedce,31,39),(0xc09bf839f3d2523c706,32,51),(0x1468cfbc9d3920e3e90,32,52),(0x3400d61e6efa37344d0,32,57),(0x1b8e865c5478d39d09e,33,45),(0x47dc68fa967980b983a,33,52),(0x7ffdda1de0348ceb3e,35,38),(0x1e6d3ea5ff2bfa522de,35,40),(0x3d7a11c0d4a22917596,35,51),(0x3e6ff1083702e10379c,35,56),(0x12add101ab9db687ea82,36,54),(0x11161ca0b686ff5952,38,43),(0x9e3cefb4bd3fbd17b3,38,45),(0x26732dd9c4cdac714d2,38,49),(0x180f9bbf58e09d1bd1,38,56),(0x135bac92f7557b22a17,39,40),(0x4ca4c71a26fa7f09ec,39,42),(0x2c01750d17f9f7bf7e,40,43),(0x142b415f3cf5ecabcc6,40,47),(0xc66fba6308277ed46,42,44),(0x1c71bdb868f048d03d6,42,51),(0x82b415b73b8544673,43,44),(0x364dee6b0c5131e3997,43,49),(0x393729c1481930ee6ff,43,50),(0x234f6014c99e8925115,43,52),(0xb2263bd81285b3b134,43,56),(0x3d0a51f76effe401d4f,43,57),(0x29313bb4e537b0dba566,44,49),(0xf37e71f824208d91899,44,56),(0x137da70dcdcb267e894d,45,45),(0x21809f557350c8cc8652,45,46),(0x29712b9638f37309fb9a,45,49),(0x207b7a2a08400de69b2e,45,56),(0x2246270abfd24bd94f28,45,57),(0x4f9a62b5d437511c827,49,51),(0x25a9d1ad10e8753fdadd,49,57),(0x530f02d198cbd7480b8,50,56),(0x666f1bb3b2528f4f9d7,53,55),(0x61565a6f8eab35094e9e,54,55),(0x12bd91286028f40d9f01,56,57),(0x2b6b1655754ec8eea898,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1243

namespace W113Vega13.C08.N1247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,80024,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x2159b,0x110010000211,[.raw 2 0x35f7ff5 12 0x136020131012f012c020608]⟩,⟨2,40371,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,80495,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13102053b053814350533052f052c01260a1d0c191e13]⟩,⟨2,20903,0x1210010000111,[.raw 2 0x1df7fd5 25 0x53b0a3a05390a380a370534053205310413060e1915012c02]⟩,⟨2,42166,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,10926,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,47049,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,59414,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,37030,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013602]⟩,⟨2,49535,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013b02]⟩,⟨2,99612,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x19751,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013902]⟩,⟨2,89865,0x110001020011,[.raw 2 0x35fdff5 26 0x13b02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x18d67,0x110120001110,[.raw 2 0x35dff57 12 0x133020134012f012c020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1247.length) := [(25889,0,0),(52417,0,1),(52248,0,2),(51761,0,3),(51916,0,4),(51683,0,5),(51893,0,6),(51499,0,7),(51736,0,8),(51480,0,9),(51951,0,10),(51908,0,11),(51694,0,12),(25906,1,1),(51612,1,2),(51731,1,3),(52607,1,4),(51689,1,5),(51896,1,6),(51489,1,7),(51697,1,8),(51425,1,9),(51952,1,10),(51903,1,11),(51700,1,12),(69614,1,40),(0x7ee64,1,59),(25850,2,2),(51859,2,3),(52176,2,4),(51904,2,5),(51763,2,6),(51995,2,7),(51864,2,8),(51992,2,9),(51722,2,10),(51705,2,11),(51905,2,12),(26038,3,3),(51837,3,4),(51991,3,5),(51912,3,6),(52018,3,7),(51937,3,8),(51875,3,9),(51931,3,10),(51934,3,11),(51990,3,12),(0x44917,3,50),(0x8a549,3,52),(0x1c439f,3,58),(26273,4,4),(51454,4,5),(51990,4,6),(50897,4,7),(51509,4,8),(50636,4,9),(52231,4,10),(52116,4,11),(51470,4,12),(26047,5,5),(51846,5,6),(52367,5,7),(52066,5,8),(52458,5,9),(51773,5,10),(51812,5,11),(52099,5,12),(26009,6,6),(51703,6,7),(51906,6,8),(51678,6,9),(52060,6,10),(52054,6,11),(0x2ae37,6,12),(0x5f546,6,14),(0x4d943,6,17),(0x35bec,6,50),(0x2e926,6,56),(0x395c1,6,58),(26452,7,7),(52237,7,8),(53151,7,9),(51487,7,10),(51614,7,11),(52350,7,12),(26049,8,8),(52313,8,9),(51867,8,10),(51900,8,11),(52004,8,12),(26734,9,9),(51421,9,10),(51550,9,11),(52466,9,12),(26076,10,10),(52133,10,11),(51760,10,12),(26053,11,11),(51797,11,12),(26038,12,12),(39732,12,44),(0x33d4e1,12,49),(66493,13,49),(0x7c6bd,13,55),(0x4c9ca,15,44),(16979,17,49),(0x2eb9c,18,44),(0x61796,18,56),(0x80701,18,59),(0x92cff,19,59),(47086,20,25),(79528,22,52),(0x2341a,22,59),(0x1f780,23,25),(0x33761,24,35),(65642,24,45),(70264,24,49),(19224,25,28),(1603,25,40),(0x5d56d,25,49),(8219,25,52),(33429,26,55),(41356,27,59),(59639,29,30),(24816,29,35),(0x4a666,29,36),(5982,29,42),(0x6c237,29,45),(0x1c2b8,29,51),(0x2ab4f,29,52),(3890,29,53),(0x4323e,29,56),(87988,29,58),(0x819e1,29,59),(0x142bd8,31,36),(0x5c002,33,44),(0x719a3,35,50),(0x2655ef,35,55),(0x29c3da,36,56),(38230,37,56),(0x3a779,39,51),(17660,39,52),(0x101c19,39,57),(836,40,43),(41242,40,44),(7734,42,59),(10824,43,52),(0xcd753,44,49),(0x7b466,45,49),(0x72ebe,45,55),(0x2155b,46,59),(0x4de32,47,50),(0x258a0,47,57),(24959,47,59),(0xfc1ee,49,49),(0x40ed0,49,50),(0x168b24,49,51),(0xe2c88,49,58),(0x8fa8c,51,59),(0x126133,55,56),(0x2a243,55,58),(0x6bafb,55,59),(0x4e4fb,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c910,![1,2,1,0,-2,-1,0,-1,1,0,-3,4,2]),(53,![9,11,-5,0,31,-14,7,-32,-10,-40,15,11,-14])]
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
theorem conclusion : AffineWireTree.Solves t1247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1247

namespace W113Vega13.C08.N1249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x741b90c2e1c38219b0d0,0x1001210101100,[.raw 2 0x1f7775f 19 0x13b02053c14240220041d0219020d0a030f0f]⟩,⟨2,0x1223eee2cc51a1f58136e,0x1001211101100,[.raw 2 0x1f7575f 25 0x13b020604143c143414331432142d012b28241a1d02104113]⟩,⟨2,0x2461c57b98e370598f478,0x110010000211,[.raw 2 0x35f7ff5 10 0x1360201310209020606]⟩,⟨2,0x263b23ba12958b1df73a2,0x110120000110,[.raw 2 0x35dffd7 12 0x13a02013402090206020308]⟩,⟨2,0x124c87d6fc681e60f2288,0x110120001110,[.raw 2 0x35dff57 10 0x1330201340209020606]⟩,⟨2,0xec06bafc398eaee3226a,0x110100200110,[.raw 2 0x35dffd7 41 0x2f73c4b3a0293394b3201af3102de2c092a012901962764240a1e3c1d048d19013402090206020308]⟩,⟨2,0x581ca9455ca42a353bd8,0x111011000211,[.raw 2 0x3575ff5 8 0x130020904013102]⟩,⟨2,0x6f34af50ead83bb2da66,0x100100110200,[.raw 2 0x37df5ff 33 0x3c3c053b1e3a1e343231372c0126021d081b0a1902181406371901370209020606]⟩,⟨2,0x40f0f8de9ed56482dca,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x9d44d01818e297f5b4a2,0x1110000000211,[.raw 2 0x15ffff5 23 0x13c020c04053c0538052c0527021d021906181e060a11]⟩,⟨2,0x14d540910f3839a7cef3e,0x1110001000112,[.raw 2 0x15fdfd7 35 0x13c020c020606053c1e3b14380f340533192c012b0f270c1d0819041704141403281b]⟩,⟨2,0x587e364bd38ceae9406ae,0x210000000111,[.raw 2 0x3dfffd5 25 0x13c02053b05341e330532052c01280a190a11020d14062315]⟩,⟨2,0xfb37d7c72420a54c4066,0x210000001111,[.raw 2 0x3dfff55 23 0x13c0203040a3a0534052c0525021902170411020d0f11]⟩,⟨2,0x3a9b9a680e6fe37b176c8,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1390203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x2922c936688d54d9fe398,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x52a4153d7d0c3990c65ec,0x110201010011,[.raw 2 0x35fddf5 19 0x53c14240220041d0219020d0a030f0f013b02]⟩,⟨2,0x11b749a2f2cf0393c2872,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13102053c05380f35053301260a1d0c190a031911]⟩,⟨2,0x717ab31a0d72832243d8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x2b847a6dec558f91a710c,0x1000101121100,[.raw 2 0x1fdd75f 29 0x131020604053c05390f3805330532052d052c081d06190418020d0f17]⟩,⟨2,0x112d6ac153cbb52ab7354,0x10110201110,[.raw 2 0x3dd7f57 14 0x12702013c01340132020904060a]⟩,⟨2,0x489bf927ba84872c1931e,0x210110000110,[.raw 2 0x3dd7fd7 16 0x13a02013c013401320209040602030c]⟩,⟨2,0x1b31974cdfb5c487cb1d0,0x210110001110,[.raw 2 0x3dd7f57 14 0x13302013c01340132020904060a]⟩,⟨2,0x2a95974824b5663cd6166,0x1001010110002,[.raw 2 0x1f775ff 23 0x1340209040a3c0531041f021d0214021214060a030f11]⟩,⟨2,0x244c2f3ece45615842ae4,0x1110100200100,[.raw 2 0x15dffdf 27 0x13c0131012506053c0538052c0527021d061902180a0614030a13]⟩,⟨2,0x18a810c5404231e27f26,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xd7f2dbed6754f40f8436,0x1110111200,[.raw 2 0x3f5757f 25 0x53c0538052c0527021d021906180a060a11013c020c020606]⟩,⟨2,0xd58cc6a7864305061e3c,0x111011200011,[.raw 2 0x3575ff5 21 0x53c0538052c0525021e021d041902160a11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1249.length) := [(0xf78b97acbb08de00fd60,6,41),(0x4871fe2de9d2f57c65cb0,13,14),(0x1a2ceb75fc5d4ea307410,13,22),(0x2bc38cf0ef72432604e60,13,33),(0x5cd0db434e4be751e4c72,13,45),(0x230a87defaf7065db9804,13,55),(0x488f6f5a12ef21a855c22,15,60),(0xe1d41feec6a47eb9bda2,16,51),(0x13245dbd78d51febc5dad6,16,60),(0x73de39de32061edd96e44,17,17),(0xa792a3c472f6b2e1653c4,17,50),(0x40f73a2bd52ade60f0474,18,52),(0x10a32ef7f4bda8cce37ab8,19,60),(0x36c670450b89e326494c,20,30),(0x30da3e43c2e535b1abb0,20,38),(0x7260fd5e6e9a74251508c,20,56),(0x871158aca9fb530a698d4,20,57),(0x24be3c1005427c0ff8f1e,20,58),(0x2172e4805fd8288d6b6c,21,29),(0x99cb563f92ff6e374064,23,40),(0x39fabaebd64028376984c,25,25),(0x364273ab352234c5213e,25,38),(0xae97e5ce8992388370e7c,26,45),(0x10669bfd5733d7e95bca0,26,55),(0x563caf3613089e7d616de,26,57),(0x3ff534f8413b69838b670,27,29),(0x40e02accc5d6ae53607d2,27,57),(0x402757cb33280131f4390,29,30),(0xbe915c97d6da36e959e0,29,40),(0x2a627eb20d0422e29a8a,29,43),(0x985863b3037caf570896,29,56),(0x4f669a7c0d9ba4cee752,30,38),(0x49a56925555f852ef894,30,45),(0x29c59dd7131d7a7817138,30,51),(0xd8278351c3866c14b7fbc,30,55),(0x2cee349a59dbacf78b358,31,32),(0x178bfd41d7626da2bbd6,31,38),(0xad923e2f0fd64a618da,31,40),(0x1548cbc4043a657120bb8,32,51),(0x28c59634cb895bc0a4270,32,58),(0x2afe13e13b47166be494,33,56),(0xed487b0625dc5b494dafe,33,60),(0x1e12bdd6c76d61c157158,36,43),(0x1de77fbf2e5a0df19ac0b,38,39),(0xbe7115e028a7b7c0118f,38,44),(0x17ed7cce24aa68f5023fa,38,49),(0x11f4dfdd7504d0fde581,38,51),(0xac0d6d50abb46dc69135,38,58),(0x14a6bb8e08ae3d205f05f,38,59),(0x34136d2ed96e9880e09,40,43),(0x95982f1ce8af69273929,40,44),(0xc21caf731dffedd1427a,40,56),(0x1573fcb19a4f3e90f6064,40,59),(0x1cf78c8fef6959b63e1ae,40,60),(0x210892e0564fecfed6857,41,44),(0x1b7ea44341c8ad807435b,41,45),(0x687532fb46bd0ecb0d5e,41,57),(0xa4783431f2b333874bad,41,60),(0xcf79ffc46a2a78a61ede,42,44),(0xc7936208f832b55d08e9,42,58),(0x27d33f6730184e478a,42,60),(0x1068d47f10fe6874076d0,43,44),(0x1596765b9fd954df8abd,43,49),(0xfc288088dec839dca7c6,43,50),(0x636e680517988d77e2a6,43,52)]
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
theorem conclusion : AffineWireTree.Solves t1249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1249

namespace W113Vega13.C08.N1251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x11d2aa07,0x110010000211,[.raw 2 0x35f7ff5 12 0x136020131012f012c020608]⟩,⟨2,0xc6712c,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0xef2816,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x32b9424,0x1010010020111,[.raw 2 0x1df7fd5 37 0x1e13a02933901fa3701e13101e12f142b012909266e215a1914180a0e640d05ee1b012c02]⟩,⟨2,0xc74d05b,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x2790091,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013902]⟩,⟨2,0xc05fe2,0x1001210101100,[.raw 2 0x1f7775f 19 0x13b02053d053905340a240220021f061d0f0f]⟩,⟨2,0x5500690,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13102053d143805360a3305300a2d052c0126101d021a0e192317]⟩,⟨2,0x2c167e2,0x1001021110001,[.raw 2 0x1f7d5fd 12 0x134012f012c020608013302]⟩,⟨2,0x3b7890f,0x110201010011,[.raw 2 0x35fddf5 19 0x53d053905340a240220021f061d0f0f013b02]⟩,⟨2,0x670f99b,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1390203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0xb80b33,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x246c575,0x110120001110,[.raw 2 0x35dff57 12 0x133020134012f012c020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1251.length) := [(0x3029b,0,0),(0x6007d,0,1),(0x601f8,0,2),(0x6031f,0,3),(0x60287,0,4),(0x6039a,0,5),(0x600c9,0,6),(0x6036c,0,7),(0x6001d,0,8),(0x601eb,0,9),(0x6030e,0,10),(0x604d0,0,11),(0x60060,0,12),(0x30311,1,1),(0x603c2,1,2),(0x602bd,1,3),(0x6021a,1,4),(0x60200,1,5),(0x60658,1,6),(0x60400,1,7),(0x60616,1,8),(0x602c2,1,9),(0x60211,1,10),(0x601b5,1,11),(0x604a0,1,12),(0x8d3d24b,1,29),(0xf328af,1,40),(0x115f41da5,1,57),(0x1126f72,1,60),(0x301e1,2,2),(0x602c6,2,3),(0x602d2,2,4),(0x6024b,2,5),(0x60393,2,6),(0x60262,2,7),(0x60409,2,8),(0x602a6,2,9),(0x60288,2,10),(0x60360,2,11),(0x603e3,2,12),(0x30174,3,3),(0x60327,3,4),(0x602e6,3,5),(0x60316,3,6),(0x602cd,3,7),(0x602d5,3,8),(0x602fb,3,9),(0x602ee,3,10),(0x602ca,3,11),(0x602e8,3,12),(0x1087c16d,3,25),(0x4b9982fd,3,47),(0x565bc162,3,58),(0x3022d,4,4),(0x60374,4,5),(0x60102,4,6),(0x6011e,4,7),(0x60272,4,8),(0x60494,4,9),(0x6043b,4,10),(0x600b3,4,11),(0x603e2,4,12),(0x301b4,5,5),(0x60233,5,6),(0x602c3,5,7),(0x6022f,5,8),(0x6039a,5,9),(0x60372,5,10),(0x60234,5,11),(0x602a4,5,12),(0x3036e,6,6),(0x60579,6,7),(0x605dc,6,8),(0x601b2,6,9),(0x60185,6,10),(0x6028b,6,11),(0x60383,6,12),(0x58049d56,6,36),(0x4767dd71,6,45),(0xecaa739,6,50),(0x1c7d6396,6,52),(0x742eca3e,6,57),(0x6135f4a3,6,59),(0x302dc,7,7),(0x6036b,7,8),(0x60172,7,9),(0x601b2,7,10),(0x6043a,7,11),(0x60173,7,12),(0x30322,8,8),(0x60348,8,9),(0x60241,8,10),(0x60103,8,11),(0x60539,8,12),(0x302ae,9,9),(0x6043b,9,10),(0x5ff55,9,11),(0x604ae,9,12),(0x36b100a2,9,52),(0x301ef,10,10),(0x60128,10,11),(0x6038c,10,12),(0x30454,11,11),(0x5fff6,11,12),(0x302e1,12,12),(0x83969b5,13,44),(0x2e76b8e,14,55),(0x1031015c,16,55),(0x12f64f0e,18,61),(0x31c0308,20,58),(0x40f8355,21,51),(0x1467a44,22,55),(0x11bba7ad,22,58),(0x28db89f3,24,44),(0x261de,24,49),(0x4fcd3d0,25,29),(0xc38c70d,25,44),(0xdb6ade,25,45),(0x3bed497,25,52),(0x1a6c22df,26,55),(0xcf46dff,27,55),(0x61a72c9,29,29),(0x3055cd0,29,30),(0x97da79d,29,31),(0x943c38,29,42),(0x1c7c2a77,29,44),(0x15442d04,29,51),(0x21381d65,29,52),(0x3ce3afbc,29,54),(0x149d31b5,29,61),(0xadf4423,30,55),(0x213883d,32,61),(0x288d88cc,33,44),(0x1766c8c3,35,55),(0x8c92710,36,43),(0x1811341d,36,48),(0x64f3d53b,36,56),(0x45eaa38f,36,61),(0x189126c8,37,55),(0xe3b87a,38,49),(0x3521f78,39,40),(0x725ad08,39,45),(0xadff5c7,39,51),(0x100c8ef4,39,57),(0xdd0407,39,60),(0x17f4bf7,42,58),(0x51f8b77,43,45),(0x11b8b04,43,49),(0x3c9daa3,43,52),(0x6bfda319,44,49),(0x4bac59a,44,52),(0x8389c7f,49,49),(0x2c1b3111,49,51),(0x526e5e0e,49,57),(0x87bad8e9,49,58),(0x141cc7d,49,60),(0x377c72ef,49,61),(0x9ba05e8,50,61),(0x29ec2ff4,52,59),(0xe5f6466,52,61),(0x4d47370e,54,55),(0x6a67dfa,56,59),(0x28cb135e,56,61),(0x25298c6e,57,59),(0x10a86d33,58,59),(0x1b094476,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbefc3,![36,-36,-11,0,-3,5,-29,2,-40,-16,-1,38,-34]),(0x6f8ab,![3,-23,-6,0,31,13,-40,-34,-16,35,26,-40,17]),(0x7ff93,![19,0,-34,0,-1,19,23,40,-8,13,5,-37,-21])]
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
theorem conclusion : AffineWireTree.Solves t1251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1251

namespace W113Vega13.C08.N1253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2eed4bfe15a2f896621fbade,0x210010000111,[.raw 2 0x3df7fd5 8 0x13602012c020c04]⟩,⟨2,0x163fce7a7fdcb9b48fd8950c,0x1210010000111,[.raw 2 0x1df7fd5 25 0x2d3e14370f3628342831012a101d08120610160e4b15012c02]⟩,⟨2,0x89aa17b23b0903de1078508,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xc3e1dcdcccfbf018098a40,0x201101111000,[.raw 2 0x3f5d57f 25 0x12c022d3e14370f3628342831012a101d08120610160e4b15]⟩,⟨2,0xfd4bf218945f558cd6c1902,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x123f37fabb712ba63e05bfc,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0xa541b1d11d7885008eb994c,0x210010001110,[.raw 2 0x3df7f57 22 0x13e021934042b052a04280a1d28130a12321101fa11]⟩,⟨2,0x13bb5fd1dff23a04a583de00,0x110010001210,[.raw 2 0x35f7f77 25 0x13e02143b1e31022b012a0a1d021b02170c150c1128063715]⟩,⟨2,0x1605b4b3cf84017f2c8caef4,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1390203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x243d31acb3518e7c92a41a46,0x110020001110,[.raw 2 0x35fff57 28 0x13e021931062b092a0129062664240a1f1e1d3c191e185a1702f717]⟩,⟨2,0xcec94bff09297fc8c81f0aa,0x110021001110,[.raw 2 0x35fdf57 13 0x13e020604193b012b01291907]⟩,⟨2,0x8af4c09fc9081cb1ab878e0,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x81908afea21e9a2ea0856fe,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13d02053e05370a23021d02190213021202110a030a13]⟩,⟨2,0xdd5c991b6155ea50aa344dc,0x10120101100,[.raw 2 0x3ddf75f 25 0x13d0203040a3e053b05340531041d02190212020e0a060513]⟩,⟨2,0x16fc58a97d5643838cd5c23a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc61159e3fced2320fdd0de,0x110120000110,[.raw 2 0x35dffd7 12 0x13a02013402090206020308]⟩,⟨2,0xe65f26c2859e552799dad68,0x1001010121100,[.raw 2 0x1f7775f 29 0x13e01340131040902060a053e053905340a240221061d02120a060f11]⟩,⟨2,0x22960b744a92e857e1c0b318,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1340209040133020604]⟩,⟨2,0xf0ac3d016058729f0169da0,0x101120110000,[.raw 2 0x375f5ff 31 0x53e053d053b053a05360a3405320f2c041d02190218020e0f190137020604]⟩,⟨2,0x2f12fd35b496d68d93bc226e,0x1000100211100,[.raw 2 0x1fdfd5f 26 0x13102323e193d1938192c042a012864231e1d1e190196036415]⟩,⟨2,0x1d8e1df182a51ff0a979df82,0x110101020011,[.raw 2 0x35ddff5 29 0x53e053905340a240221061d02120a060f11013e01340131040902060a]⟩,⟨2,0x96f536636b7b81b998b4c54,0x1101021010011,[.raw 2 0x177ddf5 25 0xa3e053b05340531041d02190212020e0a060513013d020304]⟩,⟨2,0x283fa8a6e5697bc14efcaee,0x110101020110,[.raw 2 0x35ddfd7 25 0x53e053a0a310220041d0219020e0a060a1101340209020306]⟩,⟨2,0x72331136e1c596209bc8a00,0x101120011001,[.raw 2 0x375fd7d 29 0x283e233b0f340a2c012b0a240e1d04170612040e0a0619170139020604]⟩,⟨2,0xf7a7379d27fa3eae10a6ce6,0x1010020100110,[.raw 2 0x1dff7d7 27 0x13902283e233b0f340a2c012b0a240e1d04170612040e3c061917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1253.length) := [(0x556c4f782a9e0b7b994feda,3,38),(0x3af924d7c3ceef3b61b9bb4,6,40),(0x1bb45d49f03e3d0f58464d54,6,42),(0x14110ca1be170bccd2738e3c,13,14),(0x348109bd9b38bd412333ffc8,13,22),(0x2289a084f1f983a053ad86a6,13,55),(0xb979681dd852a218656e830,14,14),(0x56ea4b3a5528be62d7a6120,14,31),(0x14f9b8fc3d82e4598824c7f6,15,49),(0x6ae14f345fcc3feb56f72254,15,62),(0xfba34c78f029a6c6b4ad2b4,16,17),(0xa7379aa00a8f494db72d60c,17,17),(0x2bda0e44f66d2ba6caa88c08,17,19),(0x25cd0bdae274f57ad3ef6888,18,18),(0xbd23b2f4aa4eba59d68089c,19,19),(0x100d20a8ee8dda1446d4e968,20,22),(0x9128bdc96eb31ce0e2f1ab2e,20,61),(0x3afec8549f6c63fd7ec83588,21,23),(0xbe395e3a158ecf588dd86b4,21,25),(0xb58fe015726cf0429ef080c,21,27),(0x3e1b42abed5de652cdaff0c,21,29),(0x31ec36085c2dcc290b53188,21,61),(0x2303dcfd097aee60f92bda90,22,24),(0xae805ef2f9f0ef951a8ace,22,38),(0x71c1b2fabcda194d049fdbf6,23,61),(0x4d92c899f174ee770853d38,24,25),(0x210fc6176992a283600678a,24,43),(0x4bf8b8702fce76c96e18ec4,25,25),(0x2268605e622ec781c20d95e,25,38),(0x6ae85e3fcfac8fd8a0aa46c,25,41),(0x39c8d2db967159344919dae,25,43),(0x1717c88b2ad59e49be12ccac,26,55),(0x182b3cfa4149aeab7a352a30,28,29),(0xd78401c5f6efae06be6c46c,29,29),(0x1bb880833621eb8c499317b4,29,30),(0x28340c0baaa0731a2f4988a8,29,32),(0x24fc7aa9d4088090e6760e2,29,40),(0xbf13c6ce706865045d02f5a,29,41),(0x677c4726561ad2333daae1a,29,42),(0x29b55040ad8e64165644968,29,43),(0x16b72f02ca91f35bf5586fa6,30,55),(0xf1d57fb66a6b312098e2f0,31,31),(0x53df8895d2d63ed900550ec,31,40),(0x57fd49d453de70453426c70,32,33),(0xbe905ef5de49922af2c5866,32,49),(0x505adc1d72c223718f0d31dc,33,62),(0x1080f60f8b0459b925543185,38,44),(0x6d86be0128cbc6fb482e691,38,49),(0x229fbbd9d24df81d5888f41,38,59),(0xaf3ab1e22b8431d24e3fab,40,43),(0xad220a9394b3f0578eef74,40,55),(0x2df5749c3e929e946c12887,40,56),(0x3de50d573d977b2063c608d,40,59),(0x5abc9ce13f964c4a26f53,41,43),(0x15cfeee6a9b11113eb2672be,41,49),(0x67c56ff97c556f150331994,41,55),(0xdbe20f1f50aa71801009bb6,41,62),(0x657c441ae6f206d36a74e1a,42,49),(0xe58d279e95da83c293ee1aa,42,57),(0x1cee7691811777366cdf27c4,42,62),(0x300932ed66dc74bd19313ca,43,44),(0xce54b258696d60e984fbcf6,43,50),(0x4308780bae54749929a28b0,43,52),(0x240c13b933aea5cf03c5f33,43,58),(0x44286e1dce953bf0f913efc,43,60),(0x79c17f0dcd83eb2c095e5cb,43,62),(0x3c4204e0173624cd9bc46993,61,61)]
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
theorem conclusion : AffineWireTree.Solves t1253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1253

namespace W113Vega13.C08.N1254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4903487d16dc,0x110010000112,[.raw 2 0x35f7fd7 8 0x13602013e020304]⟩,⟨2,0x1c3468b3000c,0x110010001112,[.raw 2 0x35f7f57 6 0x13502013e02]⟩,⟨2,0x219c1dd73f68,0x110010000211,[.raw 2 0x35f7ff5 10 0x1360201310209020606]⟩,⟨2,0xbeb59d7835e,0x1010010020111,[.raw 2 0x1df7fd5 35 0x1e13a02933901fa3701e13101e12f142b012a09266e215a1914186e0d05ee19012c02]⟩,⟨2,0x16b1a8a6c794,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x67be7f70d96,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020c04012c02]⟩,⟨2,0x95b8cebf5f0,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013602]⟩,⟨2,0x3a46fcf15d6,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c020136020c04]⟩,⟨2,0x418b4468112,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x2b05d41dba00,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x62c8b4f3a7e8,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13102053805330220021d0419020d0a090a0f]⟩,⟨2,0x263b7366c6f8,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1390203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x1683db41a148,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x13d51b483e70,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013902]⟩,⟨2,0x3436fcb2f40,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1340209040133020604]⟩,⟨2,0xf3cb2ff7eb0,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x1340209020606013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1254.length) := [(0x2b2033317d050,1,6),(0xb13d96786fce0,1,12),(0x1fb356f0eaf0,1,17),(0x260606b335b20,1,51),(0x1c8ef0fd206e,3,38),(0xf9259d8adf6,3,41),(0x40a949592fa8,3,43),(0x3d0713e37284,6,39),(0xf120128c3ce0,6,45),(0x17cbe3ab6d610,6,51),(0x8771060ee47c,6,52),(0x473e85e97648,13,29),(0xcb7e3c93bf8,13,49),(0x718c29f80508,17,49),(0xeafdcc66778,17,57),(0x9432445fb634,20,44),(0xb9015beacb60,21,58),(0xbc241940d6da,23,44),(0x815599323000,24,45),(0x5ac9ccef7306,24,55),(0x870785c46d24,25,29),(0x4a6fa3ae2740,25,36),(0x9b01194f0,25,40),(0x5d87a4e04e10,25,45),(0x9ae411abcaa8,25,52),(0xbb995dd687f8,25,55),(0xaeceefdd5988,25,60),(0xd5be9a570178,25,61),(0xa287f6c91618,25,62),(0x367d8a850dde,26,55),(0xd02cea2784b2,27,55),(0x4ac187faf824,29,29),(0x19b8f842bdf8,29,30),(0xb9e4531be076,29,39),(0x7e750d23f2,29,40),(0xec382e27814,29,45),(0x5ed54165ac8c,29,51),(0xb30407117fb0,29,52),(0x8d300e43f0a,29,53),(0xaadb22158148,29,56),(0xba2b220f09f8,29,61),(0x767bd0364fe4,30,55),(0x2eb45dc2e710,32,49),(0x51ff559b5ed2,33,44),(0x85fa2d123dd0,33,57),(0x35ac5e03ea90,33,58),(0x94897f999128,35,50),(0x17cfb7300ef0,36,43),(0x21318b2bf4a48,36,56),(0x835a71ed4d2,38,44),(0x17bb8f7a8fe08,39,51),(0x26353528b537,40,55),(0x2251c6ac0dca,41,44),(0x14cd24f0f02c,43,45),(0x16ad476fe284,43,50),(0x35c7354f40c,43,52),(0xe57a484be2b,43,55),(0x2a203955388,43,61),(0x11197a07d70e0,44,49),(0x10fc15e610e47,44,61),(0x2f75757391720,45,45),(0x13a1769b9f3e6,45,47),(0x275a3be7c374,46,49),(0x1ee1e957ccc9a,47,57),(0xc7670b7b0ec8,47,58),(0x2c012539e1a6,48,49),(0xd25ed5176806,49,54),(0xb27e22d53ccc,49,57),(0x33cf902e29efc,49,58),(0x20241b6b1ca0,52,61),(0xe1bfc02c9333,55,61),(0x9ff1caa458d8,56,61),(0x1a820d8f5d50,58,59),(0x14ee1a44c5628,60,61),(0x178c83380076c,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1254

namespace W113Vega13.C08.N1255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x26b3c,0x110010000211,[.raw 2 0x35f7ff5 12 0x136020131012f012c020608]⟩,⟨2,0x3d58e,0x110010000112,[.raw 2 0x35f7fd7 21 0x136020f3a05310a24021d021b0217021402121411]⟩,⟨2,19765,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,16128,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,47554,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0x364f6,0x1000100121100,[.raw 2 0x1fdf75f 21 0x1310205380533052f052c0220021d0419020d0a11]⟩,⟨2,23431,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,2956,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013602]⟩,⟨2,182,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,4025,0x1001001211001,[.raw 2 0x1f7dd7d 35 0x13a0202de3901fa36643401e13301fa2e01e12c0e2a06297d27321e5a1d321805d519]⟩,⟨2,0x19dee,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1390203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,33108,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,76453,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x134012f012c060133020604]⟩,⟨2,1760,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x13a02013302]⟩,⟨2,35721,0x121101011001,[.raw 2 0x375dd7d 23 0x53a0a380a3705310a2c0525081d02180a060f13013902]⟩,⟨2,694,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1255.length) := [(9836,0,0),(19864,0,1),(20241,0,2),(20107,0,3),(19535,0,4),(19939,0,5),(19923,0,6),(19896,0,7),(20199,0,8),(20790,0,9),(20052,0,10),(19806,0,11),(20252,0,12),(9743,1,1),(19448,1,2),(20016,1,3),(20375,1,4),(19903,1,5),(19679,1,6),(20532,1,7),(20138,1,8),(19968,1,9),(20517,1,10),(19259,1,11),(19564,1,12),(0x3febe,1,37),(0x1d83f,1,38),(0xc1dc6,1,50),(9763,2,2),(19776,2,3),(19772,2,4),(20100,2,5),(20074,2,6),(20534,2,7),(20098,2,8),(20108,2,9),(20280,2,10),(19494,2,11),(19301,2,12),(0x1be484,2,57),(9863,3,3),(20096,3,4),(19994,3,5),(20094,3,6),(19986,3,7),(19894,3,8),(19628,3,9),(19856,3,10),(20010,3,11),(19749,3,12),(882,3,40),(10669,4,4),(19664,4,5),(19662,4,6),(19569,4,7),(19920,4,8),(18901,4,9),(19797,4,10),(20107,4,11),(20417,4,12),(9954,5,5),(20016,5,6),(20024,5,7),(20041,5,8),(20273,5,9),(20001,5,10),(19830,5,11),(19983,5,12),(9775,6,6),(19807,6,7),(19818,6,8),(20429,6,9),(20175,6,10),(20083,6,11),(19953,6,12),(0x356b4,6,20),(9444,7,7),(19512,7,8),(20024,7,9),(19336,7,10),(21073,7,11),(20649,7,12),(58066,7,58),(9727,8,8),(19454,8,9),(19635,8,10),(20600,8,11),(19920,8,12),(9831,9,9),(19483,9,10),(20415,9,11),(19316,9,12),(9654,10,10),(20699,10,11),(20318,10,12),(9328,11,11),(19415,11,12),(9631,12,12),(36819,13,39),(22721,13,49),(65031,13,55),(0xb79de,13,58),(26397,14,57),(0x27258,15,57),(0x347a7,16,58),(0x44dc1,17,49),(0x4fb19,17,57),(58510,18,44),(61785,19,29),(0x1c09d,19,57),(0x37d55,20,25),(66525,20,44),(0x3e093,20,45),(0x9903b,20,51),(0x197f5,20,56),(0x6d586,21,51),(0x388bb,21,57),(0x4c816,23,44),(81385,25,25),(0x1f8a8,25,29),(0x117402,25,36),(0x23850,25,52),(0x29443,25,55),(0x1b983,25,58),(0x2019b,26,55),(27624,29,29),(0x1baa6,29,30),(88705,29,39),(17928,29,41),(2207,29,43),(6764,29,45),(0x1ea7a,29,50),(17730,29,51),(0x26bf3,29,52),(0x87c3c,29,53),(0x2e12b,30,55),(53978,32,51),(0xa324c,33,51),(0x304d3,33,57),(0x11e1bb,36,56),(0xd89db,37,44),(0x41116,37,53),(0xabdb8,39,52),(11478,40,58),(8085,41,55),(7371,42,51),(14846,42,56),(33548,43,50),(0x131955,44,49),(0x97c1e,44,58),(0x1ab1c,45,49),(0x7c9c1,49,51),(0x75e0a,49,56),(0x33515,50,53),(0x68949,50,54),(0xb6648,52,55),(0x27184,52,58),(0x90876,53,55),(0x8e04a,53,58),(0x32655,54,55),(0x1a166,56,56),(0x2f7cd,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1484,![2,24,20,0,-9,2,0,-36,-17,-10,-26,40,21]),(331,![12,-7,9,-3,-40,8,9,4,-2,25,-2,3,-10]),(215,![5,-21,-9,3,3,8,-40,-12,-21,7,19,17,-10]),(558,![29,-1,-14,-15,-3,10,13,12,-17,-40,-10,8,-30])]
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
theorem conclusion : AffineWireTree.Solves t1255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1255

namespace W113Vega13.C08.N1257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x19651f7f3a896ef6a0,0x110010000211,[.raw 2 0x35f7ff5 12 0x136020131012f012c020608]⟩,⟨2,0x1e16eea2dc08104b0e,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x1eba38205fdbcd83ba,0x1110010000211,[.raw 2 0x15f7ff5 14 0x136020c04013a012f012c020608]⟩,⟨2,0x38dd485fb32514bdd8,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1728e75a2cb7cfc3a2,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13202013002]⟩,⟨2,0x305e73f5568921ea30,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013602]⟩,⟨2,0x4554bc177b8822f9e,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x10fdc7ab7f3015d37c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13602012c020c04]⟩,⟨2,0x83d622d5e956475d0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x6394d445f37eb2b82e,0x110120001110,[.raw 2 0x35dff57 12 0x133020134012f012c020608]⟩,⟨2,0x344c9e488a7aebee9a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x4519df519253ae1f12,0x1010010102110,[.raw 2 0x1df77d7 6 0x12d02013902]⟩,⟨2,0xf3b610db089cd6a16,0x1010010101210,[.raw 2 0x1df7777 19 0x12d020a3a05390534021d021b0211040e0a0f]⟩,⟨2,0xf41c81d2ea74e8a34,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x134012f012c060133020604]⟩,⟨2,0x37fb7a40babdaee3c,0x1001021110001,[.raw 2 0x1f7d5fd 12 0x134012f012c020608013302]⟩,⟨2,0xc3581f55282b23224,0x100101111002,[.raw 2 0x37dd57f 10 0x1390224022306012f02]⟩,⟨2,0x2353b0e112e12880a,0x101101010201,[.raw 2 0x375ddfd 19 0xa3a05390534021d021b0211040e0a0f012d02]⟩,⟨2,0x5cd57a490f0752a02e,0x100121100,[.raw 2 0x3fdf75f 22 0x13a02022901260a210a1f0a1a0a160a11420d01a511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1257.length) := [(0x11378e9262b3ff8f64,3,40),(0xbabf52fa1ad27b4c6,3,43),(0x1ab52b03f60a609eac,6,40),(0x338960df2554f39dde,6,42),(0x66542969760c2cc930,13,29),(0x4d8ca232d47462204e,13,45),(0x32c781856bf70f3f0c,13,55),(0x433d9f772914609102,14,50),(0xe062039719ce137e08,15,55),(0xeb0cb90502d8d29448,16,51),(0x14a3f1345199b4cdb4,17,50),(0x83ae2c9720bf232bcc,19,49),(0x7f46ba6b9e3e556c84,19,50),(0x1d7bcc111d109cb1a4,20,20),(0x12e29f535aa9882750,20,21),(0x7648e5970aea2d0830,20,37),(0x8c50fb2bd5cbbf8c4,20,38),(0x93fba034e4a63ced18,20,56),(0x8184f4c935857cbcec,20,58),(0xd9d92f721cc7d21c,21,25),(0x1c36c5373286ee1058,21,44),(0x655e52fbaae2dfba66,22,58),(0x6a96bffc5151bb30a4,23,52),(0xaf8dd87efe107b9bfe,24,45),(0x2ee9914249f52790f4,25,25),(0x680f0418cf2d120238,25,29),(0x79aa0c34f0bdb3440,25,38),(0xd38fe322aef935d50,25,40),(0x16abf768925ee72c4ac,25,45),(0x9672a92e4c28517746,25,47),(0x2446df1bfbba0eea86,25,52),(0x4037e00e2502098db8,26,55),(0x9b5a90c9c647ae962,26,58),(0x5f67f0d390ca1b5d6,29,38),(0x85ee2512cfb8bc9010,29,39),(0x6b8a659373a920e22,29,40),(0x64933c105b9653c30,29,41),(0x46927ae6e1ead6ddee,29,44),(0x463df0f03a11b57f88,29,45),(0xa1ac7116472533e798,29,51),(0xc0deb3ce8b06965a1a,29,56),(0x10f1a29442ac96caf8,30,49),(0x15a0913b2abf77a972,30,55),(0x6d1987c002db59fd56,30,58),(0x3f306eab808d7ab268,31,36),(0x4a3fd392b5043b4346,31,56),(0xbbf9141c1ae0748cfa,32,51),(0x59bb8c96f5a936de04,32,57),(0x7498185e823a96b654,33,51),(0x2fcbe13cc11d40edc5,38,44),(0x157b68bccf5b119eba,38,45),(0x13c06ae35f1b8ec2d0,38,57),(0x2b100d9122fc929395,38,58),(0x2faf27a6ee3033b5,40,40),(0xd3bf831101d25d28b,40,55),(0x23ae8e35d134957afe,40,56),(0xdf3797b64c52283c1,40,57),(0x7ff651e631e3ebf2d,40,58),(0xdd73d6c04b70b564,41,45),(0xf7b0becfdeec21900,41,58),(0x12c17fc13a53297870,42,51),(0x155fc5aba2e51f616b,42,57),(0x161cd522c5dc80bdef,42,58),(0x1d08a9d4b555debabc,43,44),(0x14ce8bfa448c0da0cc,43,51),(0x125b975785fd82746,43,57),(0x2b8bab178114933ffa,43,58),(0x2162effb28d621c8296,44,49),(0x9a2efa04a045c4dbd9,46,49),(0xc104539f22cda87c96,46,55),(0x8a1d0eddbfd5f2ddd3,49,53),(0x1925bad199705c40255,50,50),(0x7dfd191271d27042d5,53,55),(0xaf059a751ce629e1a,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1257

namespace W113Vega13.C08.N1258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x181a6f1d,0x110010000211,[.raw 2 0x35f7ff5 12 0x136020131012f012c020608]⟩,⟨2,0x3d1405,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x9fdccb9,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x2d90523,0x1000100121100,[.raw 2 0x1fdf75f 21 0x1310205380533052f052c0220021d0419020d0a11]⟩,⟨2,0x40f3579,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x2167c1d,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13102013a02]⟩,⟨2,0xbb88951,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2730838,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x134012f012c060133020604]⟩,⟨2,0x21b31e3,0x101101012001,[.raw 2 0x375ddfd 6 0x13902012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1258.length) := [(0x3e865,0,0),(0x7d4aa,0,1),(0x7d3bc,0,2),(0x7d254,0,3),(0x7d5fc,0,4),(0x7d5d5,0,5),(0x7d466,0,6),(0x7d267,0,7),(0x7d611,0,8),(0x7d35c,0,9),(0x7d233,0,10),(0x7d30c,0,11),(0x7d50b,0,12),(0x3e7be,1,1),(0x7d28a,1,2),(0x7d58c,1,3),(0x7d500,1,4),(0x7d5a7,1,5),(0x7d091,1,6),(0x7d2fd,1,7),(0x7d26b,1,8),(0x7d7c4,1,9),(0x7d8f7,1,10),(0x7d0f8,1,11),(0x7d161,1,12),(0x7546d935,1,52),(0xdca10429,1,58),(0x3e9c5,2,2),(0x7d514,2,3),(0x7d422,2,4),(0x7d476,2,5),(0x7d27f,2,6),(0x7d31e,2,7),(0x7d32e,2,8),(0x7d560,2,9),(0x7d602,2,10),(0x7d37f,2,11),(0x7d2f2,2,12),(0x3eafe,3,3),(0x7d368,3,4),(0x7d314,3,5),(0x7d431,3,6),(0x7d1e8,3,7),(0x7d3b8,3,8),(0x7d2d8,3,9),(0x7d418,3,10),(0x7d6c7,3,11),(0x7d4ea,3,12),(0xd3cb90b6,3,51),(0x83ecc309,3,56),(0x3e999,4,4),(0x7d28f,4,5),(0x7d24c,4,6),(0x7d373,4,7),(0x7d17f,4,8),(0x7d330,4,9),(0x7d285,4,10),(0x7d610,4,11),(0x7d5e5,4,12),(0x3e8e1,5,5),(0x7d640,5,6),(0x7d602,5,7),(0x7d3f9,5,8),(0x7d1e9,5,9),(0x7d183,5,10),(0x7d486,5,11),(0x7d4da,5,12),(0x3e78f,6,6),(0x7d424,6,7),(0x7d150,6,8),(0x7d659,6,9),(0x7d6dc,6,10),(0x7d62c,6,11),(0x7cfba,6,12),(0xea654df,6,20),(0x1577e6c4,6,25),(0xa9430b81,6,44),(0x11104c47e,6,45),(0x5f9d292,6,49),(0x3088d417,6,50),(0xec71206,6,51),(0xadd8bae,6,52),(0x3eb01,7,7),(0x7d5a7,7,8),(0x7d38f,7,9),(0x7d2a7,7,10),(0x7d402,7,11),(0x7d0c6,7,12),(0x3e8ce,8,8),(0x7d4c5,8,9),(0x7d4d6,8,10),(0x7d657,8,11),(0x7d0e9,8,12),(0x3e81e,9,9),(0x7cf97,9,10),(0x7d760,9,11),(0x7d6b3,9,12),(0x3e7c9,10,10),(0x7d9cf,10,11),(0x7d699,10,12),(0x3e5ac,11,11),(0x7d2d2,11,12),(0x3ea6d,12,12),(0xdf42b90,13,39),(0x2b8e871,13,57),(0x620971c,20,25),(0x4ab503,20,43),(0x11c3dd8c,20,51),(0x344dd93,20,55),(0x2b2a9155,21,51),(0x75c6bc,24,29),(0x1bcf200f,24,44),(0x1082cc7c,24,45),(0x12321b55,25,29),(0x1cd721b,25,37),(0x29e622,25,38),(0x3fac8c,25,40),(0x339ba80,25,47),(0x2c75d2c1,25,49),(0xf0cb1f2,25,55),(0x209b846,27,29),(0x6e77b7a,29,31),(0x11a0eb8a,29,39),(0x5b7601,29,43),(0x17e76887,29,44),(0x309e6d1f,29,51),(0x18b5fba,29,52),(0xf68499b,29,53),(0x1b38ea61,29,54),(0x2196d9df,29,56),(0xdadd4d1,29,57),(0x588e2dcd,35,52),(0x445f647,36,43),(0x1d51fc73,36,54),(0xead0985,36,56),(0x272d36d5,37,55),(0x23ad26,38,44),(0x5f306aa6,39,45),(0xcbbcc70,39,51),(0x175543dd,39,52),(0x3aa4989,39,56),(0x16d73c35,39,58),(0x1173af,42,55),(0x1dad273,43,44),(0x26ec6d3,43,45),(0x1d862c3,43,50),(0x2154fe7,43,52),(0x39907f3f,44,49),(0x34bfe642,44,51),(0x30416181,44,55),(0x7ce6c48,44,57),(0x50508018,45,47),(0xfed4b45,45,48),(0x112e8fa7,45,51),(0x2244c05d,45,57),(0x11990f2df,49,51),(0x378b0bcc,52,55),(0x3dd89689,52,57),(0x7edd74d8,54,55),(0x3182b72d,55,56),(0x14af8e13,55,58),(0x7040c09,56,57),(0x47d54d83,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x907e4,![12,-11,-14,0,-6,9,24,40,4,-7,10,-27,-35]),(0x48923,![21,-16,-9,-8,-23,6,-40,11,-30,9,2,38,-27]),(0x2263df8,![2,-1,4,-4,-4,-4,2,2,2,-2,-3,2,1]),(0x53a24,![31,-8,-14,-40,25,4,-17,2,-16,4,-26,-32,22]),(0x6e97764,![1,1,0,0,-2,0,1,-1,-2,-1,-1,4,0]),(0x231545,![18,-12,-7,-16,-22,1,0,40,1,1,-5,-1,-32]),(89806,![9,-33,-12,7,8,13,-14,7,-4,29,36,-40,-21]),(0x214d007,![2,-2,0,0,-1,0,-4,-1,-1,-4,1,4,-3]),(57041,![22,-24,2,-1,-9,5,-39,-12,-15,-40,10,35,-34]),(0xafd44,![39,2,0,-3,-23,-25,17,40,-8,-7,-5,-9,-7])]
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
theorem conclusion : AffineWireTree.Solves t1258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1258

namespace W113Vega13.C08.N1261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3be352a,0x110010000211,[.raw 2 0x35f7ff5 10 0x1360201310209020606]⟩,⟨2,0xd68ec26,0x110010000112,[.raw 2 0x35f7fd7 21 0x136020f3905310a24021d021b0217021402121411]⟩,⟨2,0x33c87a9,0x1201101111000,[.raw 2 0x1f5d57f 8 0x132020604013602]⟩,⟨2,0x9f25c5,0x1001100111200,[.raw 2 0x1f5f57f 8 0x131020904013002]⟩,⟨2,0x2e627e1,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020c04012c02]⟩,⟨2,0xbfd7d28,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0xcea3d0,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x536cd5,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x42bfdd1,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x180ab59,0x1210010001111,[.raw 2 0x1df7f55 8 0x135020c04013702]⟩,⟨2,0x20126,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x137020c04013502]⟩,⟨2,0x2ff5e42,0x1001010110002,[.raw 2 0x1f775ff 8 0x134020904013802]⟩,⟨2,0xa0feb71,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x139386d,0x110101001112,[.raw 2 0x35ddf57 8 0x138020134020904]⟩,⟨2,0x29b1924,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1261.length) := [(0x2c03e,0,0),(0x58262,0,1),(0x580e1,0,2),(0x581e7,0,3),(0x5833e,0,4),(0x5818d,0,5),(0x581ae,0,6),(0x58308,0,7),(0x581a3,0,8),(0x580a6,0,9),(0x580fd,0,10),(0x58199,0,11),(0x582c1,0,12),(0x2c09d,1,1),(0x581c8,1,2),(0x581e4,1,3),(0x5802a,1,4),(0x58214,1,5),(0x58308,1,6),(0x58289,1,7),(0x58165,1,8),(0x5814c,1,9),(0x581a1,1,10),(0x5819b,1,11),(0x5811e,1,12),(0x2452dc10,1,13),(0x42b5fee,1,37),(0x2ec775c,1,38),(0x1b225c3,1,40),(0x2c034,2,2),(0x58166,2,3),(0x583a1,2,4),(0x58179,2,5),(0x58090,2,6),(0x58244,2,7),(0x58299,2,8),(0x581e8,2,9),(0x58220,2,10),(0x580d2,2,11),(0x581ea,2,12),(0x2c0ba,3,3),(0x581db,3,4),(0x58195,3,5),(0x581ce,3,6),(0x581b2,3,7),(0x581cb,3,8),(0x581c4,3,9),(0x270d93c0,3,10),(0x581de,3,11),(0x581a4,3,12),(0x93c7aa9,3,40),(0x330c97a5,3,45),(0x113a4123,3,52),(0x2bf7d,4,4),(0x58269,4,5),(0x581f2,4,6),(0x57fd6,4,7),(0x58175,4,8),(0x582c0,4,9),(0x58241,4,10),(0x581d1,4,11),(0x58077,4,12),(0x143078e,4,29),(0x2c0cb,5,5),(0x5811c,5,6),(0x581a5,5,7),(0x581de,5,8),(0x581c3,5,9),(0x581bc,5,10),(0x58172,5,11),(0x581f3,5,12),(0x2c20a,6,6),(0x583bb,6,7),(0x580e9,6,8),(0x57fd6,6,9),(0x58053,6,10),(0x582c9,6,11),(0x5823c,6,12),(0x63c41782,6,45),(0xf81e1a1,6,55),(0xbe24c68,6,56),(0x2c0b8,7,7),(0x58065,7,8),(0x580d6,7,9),(0x58081,7,10),(0x58361,7,11),(0x581a0,7,12),(0x2c0d7,8,8),(0x5825c,8,9),(0x581e9,8,10),(0x581d3,8,11),(0x581ac,8,12),(0x2c14f,9,9),(0x5824a,9,10),(0x58116,9,11),(0x5820d,9,12),(0x2c0ed,10,10),(0x581ae,10,11),(0x5822a,10,12),(0x33b15e71,10,44),(0x20903dfa,10,51),(0x2c0b5,11,11),(0x58176,11,12),(0x2c06d,12,12),(0x48539c2,13,39),(0x126e2b33,13,49),(0x13a0af1e,13,57),(0x41df27,14,14),(0x1401beb,16,57),(0xdbd9c26,20,25),(0x24756eb,20,44),(0x4f7746f,20,51),(0x8ed6377,20,53),(0x11e345ac,20,55),(0x1de3be83,24,45),(0x120cfe9,25,29),(0x3c887fb3,25,36),(0xc4d822,26,29),(0x148a603,29,30),(0x4d1d4c,29,38),(0x322cc53,29,39),(0x12bc21,29,41),(0x14a5602,29,43),(0x16bbe16e,29,44),(0x2cb7a6c2,29,45),(0x58bed54,29,49),(0xdce2302,29,51),(0x3e5b952,32,45),(0x171bfa67,32,51),(0x35bdc6,33,45),(0x6bfb0be,34,57),(0x4e18cb6,36,43),(0x5e448f30,36,51),(0xdde72f5,37,54),(0x60c60,38,45),(0x13dfcc5,38,49),(0xeb9f21,38,55),(0x26fece25,39,44),(0xcd7d0ec,39,51),(0x1111a9ad,39,52),(0x6e6508,40,44),(0x676f04,41,57),(0xab023,42,45),(0x26a61b7,43,45),(0x20f77c6,43,49),(0x1bd4f78,43,50),(0x1770059,43,52),(0x820c08df,44,49),(0x66b8b37a,45,45),(0x60eaf82f,45,47),(0x74928714,45,49),(0x1fd3e4eb,45,51),(0x5d00d82b,47,51),(0x13f8ad10,49,49),(0x6a837072,49,51),(0x1ad0987a,49,52),(0x278f363c,49,55),(0x23535efd,50,57),(0x3be0e372,51,56),(0x21dbe15a,52,57),(0xbfa1add,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x55e23be,![1,-3,-2,0,-1,1,1,4,2,1,3,-4,-3]),(0x2406e,![11,-32,-21,0,-8,6,11,40,21,6,27,-38,-28]),(0x39959,![23,-12,23,0,-40,7,12,-20,-8,9,4,7,-15]),(0x142a3aa,![1,1,-1,0,-1,0,4,3,-1,-2,-2,1,0]),(8017,![11,15,-12,0,-10,-5,40,27,-14,-24,-18,15,1])]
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
theorem conclusion : AffineWireTree.Solves t1261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1261

namespace W113Vega13.C08.N1263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8f1fbf674c6ec0bad0,0x110010000211,[.raw 2 0x35f7ff5 12 0x136020131012f012c020608]⟩,⟨2,0x3ac61390bf690817ae,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0xa975b507a9cbd0d986,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1310204f13a04f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15]⟩,⟨2,0x5ceecd83a1394de7ee,0x210010000111,[.raw 2 0x3df7fd5 8 0x13602012c020c04]⟩,⟨2,0x77ec03101697c8be44,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x104646343736ac6d48,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13202013002]⟩,⟨2,0x360d979586b7f5ac5e,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x137020c04013502]⟩,⟨2,0x35dd9c54c1311dd55c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x5660f7e91d605b4bc,0x110121001110,[.raw 2 0x35ddf57 12 0x1330206040134012f012c06]⟩,⟨2,0x592f58f1f71d74e176,0x110120001110,[.raw 2 0x35dff57 12 0x133020134012f012c020608]⟩,⟨2,0x6b6578fe13435ca064,0x10010201110,[.raw 2 0x3df7f57 20 0x13a021934042b052a04290a1d3212321101fa0f]⟩,⟨2,0x231f462e305cbdbf58,0x1001010110002,[.raw 2 0x1f775ff 10 0x134012f012c06013802]⟩,⟨2,0x1c257f68a445f66338,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1f84dacc258db51e24,0x1101101210001,[.raw 2 0x175ddfd 20 0x1934042b052a04290a1d3212321101fa0f013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1263.length) := [(0x6fc6a140010cb02d16,1,49),(0x112f53f8085a2311140,3,13),(0x6c242e9ab91c6485474,3,14),(0x349682d4311c9139ae8,3,32),(0x7298459f8d6ed9599a,3,40),(0x6006a58d53202f2698,3,43),(0x9e06631f930b56a35e,3,54),(0x20bfbd49c0562d60f4c,6,6),(0x1093565d666b7a5a84,6,20),(0x38d8a00ee48cdfd00,6,21),(0x81642e4263200853c0,6,23),(0x9452669d8d3c5f28b4,6,25),(0x48e73371415dd3dd06c,6,55),(0x49761a684add6fc482c,12,14),(0x1d7942109961d26304,13,25),(0xc560b6c77ddea74b48,13,29),(0xea8b03ca08fea9b83e,13,45),(0x111d1a75b0bb4d0718a,13,49),(0xcb7cc0657f1b006fdc,13,50),(0x28a16cbc39d49ff9312,13,58),(0x5c1dfae6fe7acb2490,14,36),(0x4dc2fce5f08080e562,14,50),(0x2ce00e9a62e9d55884,16,29),(0x2c7ef10e73a3a97b884,17,49),(0x528bbd6fc486f4f5a0,20,24),(0xaf32395ab0caa5cba,20,38),(0x56fdc6a5e71833a692,20,55),(0x24c9a3cd0615bc3e80,20,57),(0x2fa7037876bc5d71272,20,58),(0x2d67b7afa64053d8b4,23,23),(0x5310fc77fe9f3cd56,23,40),(0xff455952dcde0b9a1c,23,58),(0x120dcdfcc839ee7e7e,24,37),(0x194c8e26072cfbe26a,24,52),(0xe820c9dae5a00af940,24,58),(0x67838e2a3e4988484,25,29),(0x8790e8eb4a7e87246c,25,47),(0x4e76525ecb66cab87a,25,52),(0x270cc88fb6ddcded74,25,58),(0x55eef98ea10a2c3788,26,29),(0x11d51fc3444b121b2f4,27,36),(0x34776d46ed14b62018,29,30),(0xc04002b10eb8e06c8,29,38),(0x5f1f1761c43ae6412,29,41),(0xef6f42185109ba9884,29,44),(0x29e41dee8d923a2944,29,51),(0x8309fce34e3ed453ce,29,53),(0x51f230ae6b3952f28e,29,57),(0x937390a28a9d95c06,31,40),(0x11d9176bfbbe8ad0e14,31,57),(0x73be11623776a9ac88,33,58),(0x8d8b0b8ede9480b058,36,43),(0xba4d8d66b475cdd6ee,36,57),(0x6489ec06f8462cbcdda,36,58),(0x46d74335dd89ca0389,37,55),(0x50f4fdbc2c34ff30b,38,55),(0x9bfeed432fec439576,39,58),(0xf4bb3351edb9cb07,40,43),(0x204f4aaaca9c43fa5,40,44),(0x59022514585dcbf4e,40,51),(0x24a4d8271f839ba797,43,50),(0x872ecfaeddac22533,43,51),(0x16ee1ecfa278cb333e,43,52),(0x1e54f545e7e96e84ab,43,58),(0x5b223804d40093b9b4b,44,49),(0x5d8ac3196b583c8a6eb,45,49),(0x23bea7df6f4168f3809,45,58),(0x173b8f7958dabeb45a3,47,52),(0x1d94879ffd4e397eaeb,49,50),(0x15d1164720fd273adbb,49,51),(0x3e422901bbced77e083,49,57),(0x5586e896242bd46b1f,49,58),(0x159106cb14ad0ef35af,50,50),(0x32d5c34fd85272ce7fd,51,56),(0x36313555f6601668b,51,57),(0x22558dee1150d109ac,56,56),(0x666a46c8a49e2d37d2,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1263

namespace W113Vega13.C08.N1265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3e37b,0x110010000211,[.raw 2 0x35f7ff5 10 0x13602013b020c020306]⟩,⟨2,45065,0x210010000111,[.raw 2 0x3df7fd5 8 0x13602012c020c04]⟩,⟨2,11672,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020c04012c02]⟩,⟨2,0x211ba,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,13111,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x137020c04013502]⟩,⟨2,56763,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013602]⟩,⟨2,0x2e1ad,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,57973,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,40632,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,81092,0x110101001112,[.raw 2 0x35ddf57 10 0x138020134012f012c06]⟩,⟨2,1141,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,15067,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x134012f012c060133020604]⟩,⟨2,39020,0x110120000110,[.raw 2 0x35dffd7 14 0x139020134012f012c020602030a]⟩,⟨2,27308,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013a02]⟩,⟨2,11897,0x1101201010001,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,2012,0x1001010110002,[.raw 2 0x1f775ff 10 0x134012f012c06013802]⟩,⟨2,17949,0x1010010101210,[.raw 2 0x1df7777 10 0x12d02013b013a013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1265.length) := [(4588,0,0),(9412,0,1),(9681,0,2),(9609,0,3),(9204,0,4),(9845,0,5),(9921,0,6),(10008,0,7),(9837,0,8),(9763,0,9),(9452,0,10),(9281,0,11),(9246,0,12),(4799,1,1),(9525,1,2),(9529,1,3),(9876,1,4),(9587,1,5),(0x6d549,1,6),(9740,1,7),(9663,1,8),(9459,1,9),(9620,1,10),(9115,1,11),(9374,1,12),(63494,1,13),(34872,1,38),(4803,2,2),(9543,2,3),(9502,2,4),(9531,2,5),(9728,2,6),(9480,2,7),(9558,2,8),(9540,2,9),(9571,2,10),(9526,2,11),(9420,2,12),(4768,3,3),(9585,3,4),(9510,3,5),(9581,3,6),(9481,3,7),(9564,3,8),(9546,3,9),(9554,3,10),(9571,3,11),(9509,3,12),(0x46d85,3,13),(0x1221db,3,32),(0x2dcca,3,40),(0x172e51,3,47),(0x4fe4a,3,53),(0x248fbc,3,54),(0x6c255,3,58),(5131,4,4),(9438,4,5),(8605,4,6),(9017,4,7),(9499,4,8),(9635,4,9),(9782,4,10),(9515,4,11),(10229,4,12),(4696,5,5),(9416,5,6),(9343,5,7),(9318,5,8),(9492,5,9),(9497,5,10),(9984,5,11),(9785,5,12),(5282,6,6),(9759,6,7),(9320,6,8),(9470,6,9),(9425,6,10),(10126,6,11),(9743,6,12),(0x216c9e,6,45),(0x6688a,6,49),(0x922ff,6,55),(0x1009f2,6,57),(4767,7,7),(9249,7,8),(9543,7,9),(9290,7,10),(10273,7,11),(10038,7,12),(4622,8,8),(9502,8,9),(9595,8,10),(9984,8,11),(10047,8,12),(4721,9,9),(9649,9,10),(9548,9,11),(9343,9,12),(4755,10,10),(9627,10,11),(9800,10,12),(0x1546e0,10,51),(4372,11,11),(8383,11,12),(4188,12,12),(75095,13,29),(0x1b72b,13,44),(0x4248c,13,45),(0x487d3,13,49),(11455,14,29),(2001,20,43),(0x25cf8,20,45),(0x52b70,20,54),(0x4196a,24,45),(61680,25,29),(0x5e66e,25,45),(40913,25,50),(55395,25,52),(0x44525,25,58),(0x3111a,29,35),(8956,29,38),(0x2c4f0,29,44),(42884,29,45),(0x1ccd0,29,48),(62975,29,52),(0x88029,29,53),(14696,29,55),(0x190aa,32,49),(0x1b662,36,43),(0xc2340,36,54),(0x61417,36,57),(8210,38,39),(14058,38,44),(6871,38,49),(57944,39,57),(7428,40,51),(31400,40,59),(50040,43,45),(6454,43,49),(38305,43,52),(0x70bc4,44,47),(0x317e79,44,49),(0xf6240,45,45),(0xc00dc,45,47),(0x1261d8,45,49),(0x88778,45,51),(0x9ea34,47,51),(0x374d5,47,52),(10854,49,49),(0x12c077,49,51),(74361,50,59),(0x1f72b,51,52),(0xea545,51,56),(0x57e68,52,57),(0xd0640,56,57),(0x85632,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13927,![2,-4,-2,0,-2,1,1,4,2,0,3,-4,-4]),(140,![26,-21,20,0,-40,-1,3,-17,-7,11,-5,25,-2]),(250,![8,10,5,0,-13,-11,-8,-23,-12,6,-7,35,40]),(423,![25,-16,-19,0,2,3,-40,13,-17,-7,1,12,-12]),(780,![20,-5,-2,0,-40,0,36,27,-10,-6,-7,17,-12]),(0x1bed3,![0,0,3,0,1,-1,-2,-4,-1,-1,-2,2,4]),(14,![14,34,-24,0,40,-33,-18,37,14,-19,-39,-28,28]),(2053,![40,-6,-12,0,-13,-7,-17,9,-28,-15,6,20,-3])]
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
theorem conclusion : AffineWireTree.Solves t1265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1265

namespace W113Vega13.C08.N1266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x83146040875b8cf8,0x210010000111,[.raw 2 0x3df7fd5 8 0x13602012c020c04]⟩,⟨2,0x2eae898ddb2e770f8,0x1210010000111,[.raw 2 0x1df7fd5 19 0x53b0a3605340a31021d0210060e140f012c02]⟩,⟨2,0x65931448ca64ecfc,0x1210010001111,[.raw 2 0x1df7f55 31 0x1913b5f355f31012b0a210a1f0a1a0a160a110a100a0f3a0e02a219013702]⟩,⟨2,0xfb0ace4c3f750ca0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x7a426ce78672d728,0x1012010001111,[.raw 2 0x1df7f55 8 0x12f020304013702]⟩,⟨2,0x2904bc1f71e5266a0,0x110010000211,[.raw 2 0x35f7ff5 12 0x136020131012f012c020608]⟩,⟨2,0x8d8d0e917fabc0cc,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x25a2e8796cb8bfdac,0x110101001112,[.raw 2 0x35ddf57 10 0x138020134012f012c06]⟩,⟨2,0x269e6a84cff16b7e0,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0xd9b07ffba239f960,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x110ccb8bb0a3eb64,0x1200100111000,[.raw 2 0x1fdf57f 14 0x13b01370131060130012f012c06]⟩,⟨2,0x55ffc844c3597e6c4,0x2000100111100,[.raw 2 0x3fdf55f 12 0x13102013b0137012f020608]⟩,⟨2,0xb195a3327e0822bc,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x6debe8bcbe7f3d6c,0x1000101111200,[.raw 2 0x1fdd57f 12 0x1310206040136012f012c06]⟩,⟨2,0x3ed90cff7e5c16a4,0x2101101010001,[.raw 2 0x375ddfd 6 0x13a02012d02]⟩,⟨2,0x1d3d646a40624b34a,0x1101201010001,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0xf18b7c3bf9c06118,0x10210101110,[.raw 2 0x3df7757 6 0x12702013a02]⟩,⟨2,0x9fd26306ad038b6a,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a022304012702]⟩,⟨2,0x12fe05d17edd4ebbc,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x351d46af300257ec,0x1001010110002,[.raw 2 0x1f775ff 10 0x134012f012c06013802]⟩,⟨2,0xaa020f959cc4bb0,0x1001021110001,[.raw 2 0x1f7d5fd 12 0x134012f012c020608013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1266.length) := [(0xeb265d3fcce000a80,1,17),(0x7c71a9293e340c430,3,32),(0x149b884e8cd3016d0,3,38),(0x31f5dc0d3e9fa2744,3,40),(0xec6cd52f116978c48,6,30),(0x11a66bb823046d83c,6,42),(0x2bf10e0e949b77628,6,43),(0x1e306cafb60afd0324,6,57),(0x5ef61d177a5289aac,13,45),(0x1cb979d2971445b0,14,14),(0x1f61c77c3897cb248,14,56),(0xb1ddbf956c42bb31c,14,59),(0xb6dfa0a599823068,15,29),(0x508c9b93b85d9d4f0,17,49),(0x2c6fe7e1d3ad017c,20,43),(0x4572324071f53e06c,20,45),(0x4a186c27a3fee798,20,48),(0xf9943e759bbfcc18,20,53),(0x37d359c3a68c5d358,20,54),(0x1db452b0a97cec7c,23,43),(0x7c7d2cab1315560,24,29),(0xb9f19798735b6f2c,24,45),(0x1a7450e3fa3f99ac8,25,25),(0x2a8dc417f29fb92c8,25,29),(0xe16403112f9c160,25,38),(0x1c3d746ee3d267b4,25,40),(0xf1a75ce530019f774,25,45),(0x50d5300dee6d0039c,25,49),(0x33b7ee5132ea7e480,25,55),(0x1b0300067223e4e58,26,29),(0x6c35aed38d0177530,26,59),(0x2299a917a41b95bf0,29,30),(0xa9775eda910dc960,29,32),(0x21be6b9d72f807a8,29,38),(0x14bfbada2ea635ab4,29,39),(0xd3e9308ee16153f0,29,43),(0xb5b5a6bae9a8013ec,29,44),(0xf673c95b63ef1198,29,45),(0x77e7f168017f2d48,29,46),(0x5149ed1ed0ef5fd68,29,51),(0x1d1accf4baeb33500,32,39),(0x43556044e85007780,32,44),(0x1602c44cada63e260,32,51),(0x1410204cedbc38fdc,32,59),(0x1a77d2d6c22889a14,33,55),(0x58258e869f453e554,33,59),(0x81135b99091143f28,35,59),(0x168952494d59d2c80,36,43),(0x13969b8bd3227a5c6c,36,51),(0xf2d23182b95a162a,38,39),(0x1b776ef97bb783e4cd,39,39),(0x1054242bb0a3c726f,39,43),(0x758f5aa0ac600b38,39,45),(0x8d5cb62b892211e78,39,51),(0x52c5d2ffee01066,40,43),(0xce50fc641f558a76,43,45),(0x5571e5e2c24a917c,43,52),(0x1db61811b339ab038,43,55),(0x2263a0b18a36116b4,43,59),(0xd21f63ecf83297960,44,49),(0x190f091e53072942ae,45,51),(0x4bf459cdaad26932c,46,59),(0x52942b9d132adea8e,47,47),(0x14fb41624f53f8543e,49,49),(0x20c1d1af5fef863c3a,49,51),(0x4c24249303df12fa6,49,58),(0xce493d76e646fe2a6,52,52),(0x10e26bfda7b30ed8c,53,59),(0x4d830db7c4bff2b56,54,59),(0x6397f1f75752dfa3c,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1266

namespace W113Vega13.C08.N1267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xfd59c8f72754b7b874,0x210010000111,[.raw 2 0x3df7fd5 8 0x136020132020604]⟩,⟨2,0x186de579c1cbba8e602,0x210010001111,[.raw 2 0x3df7f55 8 0x135020137020c04]⟩,⟨2,0xf27026e45342237518,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13202013002]⟩,⟨2,0x34c350865cd88654d0,0x210011000111,[.raw 2 0x3df5fd5 6 0x13002013202]⟩,⟨2,0xd6579e4635084ad4e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x7ec7a75f0f36485e12,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020c04012c02]⟩,⟨2,0x135f9a81449558fdfe6,0x100101111200,[.raw 2 0x37dd57f 10 0x1310130012c06012f02]⟩,⟨2,0x14d080986f5655cd0,0x110021000111,[.raw 2 0x35fdfd5 21 0x130020f380a3305320531021d061702140a031911]⟩,⟨2,0x1a37bf96b381680629e,0x1001020110001,[.raw 2 0x1f7f5fd 28 0x4f138019635132b0d2a01280a1a3c173c163c1206a0130133020604]⟩,⟨2,0x96d2b73f52451c0d84,0x102101110000,[.raw 2 0x37dd5ff 8 0x13702012f020304]⟩,⟨2,0x254386e63bb7e6b4be,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0xf90c59f53b838e21a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f0201310130012c06]⟩,⟨2,0x696f8c8ffdeeebb7fc,0x1000100121100,[.raw 2 0x1fdf75f 17 0x1310205381e3501260c1d0a190a061e0d]⟩,⟨2,0x1a86791d5a6c14a2a0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x1585f55d3145c9e2ee,0x1001010120000,[.raw 2 0x1f777ff 27 0x13802012a02290128022601a2210a1e1e1a0a140a120a0e02ca15]⟩,⟨2,0x147d5a52f3b25cefc4a,0x1001010121000,[.raw 2 0x1f7777f 19 0x138020304193805310530012a1421021d1e0d]⟩,⟨2,0xec71f73e56a9b007ae,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x236902bc6c93d7c62a,0x110101020111,[.raw 2 0x35ddfd5 19 0x193805310530012a1421021d1e0d0138020304]⟩,⟨2,0xc67b3035fb88041bb4,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1267.length) := [(0x1efd6ceb12847c8960c,1,13),(0x1fdc1d39582f8a692a8,1,14),(0x98eef4a7ddf3583888,1,18),(0x2aab16e96f2505cb04c,3,32),(0xc87d97411cd41bd61c,3,38),(0x10de870160b421eeffe,3,40),(0xcfddcc9514760c895c,3,41),(0xb7d66c8effa5dbc7c8,3,42),(0x2cc84f7d102c27665ce,3,43),(0xfad3f420ed59ba7680,6,32),(0x13dc40198a29f273ba,6,42),(0x6fbbe11494fa45a5e9c,12,19),(0x638eb59d1f9b3f7bae,12,43),(0x2ba165a436673e4be1c,13,35),(0xd6d92e6b4d96757d34,13,45),(0xf5a33e521edac5f83c,13,53),(0x1b598fde2b80531a04,14,29),(0x6e6448faae8574409c,14,33),(0x155731cd294d520bf70,14,49),(0x7d69fa1076acdd3b40,15,45),(0x12b72be0f663867c568,16,49),(0xe7568e2a5876039060,17,17),(0x701bea631dccc6f73c,17,29),(0x32ad9090224f6b4222e,17,49),(0x77c77f395c168fe890,18,25),(0x2c28cae03738c76bfbc,19,29),(0x4eacf7082404d7ef556,19,49),(0x1586331882f240b878,20,21),(0x463b92cc3ba72cf628,20,32),(0x728d346e0bcadb1230,20,39),(0x55ee9f7bea4e5d03368,20,45),(0x310b13c6ab35230b314,20,56),(0xcf96e786b3b0051b9c,21,29),(0x22dbba400d2383d06b8,21,56),(0xbccd1f263720f17918,22,29),(0x180f2946457dbadb556,22,47),(0x149b447ed2e95e497fe,22,49),(0xee63d94713331e60b8,23,55),(0x56a798e065acacf98e,23,56),(0x1dbfce349421fc0f1e4,24,35),(0x17522e1da9ee3d8d394,24,45),(0x46cfc68336715d6206,24,56),(0x1b6bd375fab1f6f1cd4,26,29),(0x2b247e79d95b2369ad8,26,45),(0x132119a0f7ab13fe944,26,49),(0x3ec5226d89782935bb0,26,56),(0x539d6b7e2c7741ef14,28,29),(0x2a6fed6948f1ea5e91e,28,56),(0x3f279bfe0a4fbc417a0,29,32),(0x48fe470623cc58a228,29,42),(0x40128f0aab69594f80,29,43),(0x171606c802ad4f51914,30,49),(0x153a64edb26ce3d8230,31,31),(0x29bb185290c568f5ce,31,42),(0x34ef456b7dd1ab8a9ba,31,52),(0x13376b83ddade3607b8,32,44),(0x494804b29123321aa16,32,49),(0xc5547f394755bddbec,32,56),(0xa6ae05c38c7ce9dd2a,33,45),(0xf99d22ee2d005b3c998,35,49),(0xd00cf084546b44da06,36,43),(0x26c81663199d037347,38,45),(0x1a573e6eec28dbb7c,38,49),(0x698b2d05ddb0bdf7238,39,39),(0x17f6eb1df05923acb,40,43),(0xc8a9901a577afb920,40,53),(0xf4305788c4f82abed6,42,56),(0x1b6b32cf59d8adcce3,43,45),(0x18905308364913cc06,43,51),(0x17273f708ddf1cfdad,43,52),(0x13ef3cadf4ef491d4aa,43,56)]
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
theorem conclusion : AffineWireTree.Solves t1267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1267

namespace W113Vega13.C08.N1268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,35570,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,66182,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,6328,0x1001100111200,[.raw 2 0x1f5f57f 8 0x131020904013002]⟩,⟨2,0x1d998,0x110010001112,[.raw 2 0x35f7f57 11 0x135021936012b012a1907]⟩,⟨2,56349,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013602]⟩,⟨2,92668,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,60386,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x1b9e4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,31096,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x30bf9,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,64066,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1340209040133020604]⟩,⟨2,0x249a0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,3398,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1268.length) := [(5917,0,0),(11525,0,1),(11597,0,2),(11662,0,3),(11727,0,4),(11741,0,5),(11683,0,6),(11806,0,7),(11874,0,8),(11979,0,9),(11973,0,10),(11579,0,11),(11474,0,12),(5890,1,1),(12002,1,2),(11733,1,3),(12582,1,4),(11647,1,5),(11056,1,6),(10844,1,7),(11604,1,8),(11038,1,9),(11775,1,10),(11963,1,11),(12006,1,12),(60438,1,13),(0xf5179,1,29),(0x1a435,1,38),(0xb61dd,1,45),(0x70f97,1,47),(0x1ef5e9,1,52),(5919,2,2),(11780,2,3),(11703,2,4),(11643,2,5),(11793,2,6),(11567,2,7),(11647,2,8),(11630,2,9),(11490,2,10),(11969,2,11),(11998,2,12),(0x5f1dd,2,45),(5901,3,3),(11682,3,4),(11787,3,5),(11702,3,6),(11779,3,7),(11672,3,8),(11707,3,9),(11679,3,10),(11660,3,11),(11804,3,12),(72489,3,40),(0x62a96,3,44),(0x3ad3e,3,52),(0x36155,3,53),(0x2ad53,3,54),(5213,4,4),(11518,4,5),(12808,4,6),(12541,4,7),(11598,4,8),(12814,4,9),(10605,4,10),(12421,4,11),(12363,4,12),(5888,5,5),(11820,5,6),(11978,5,7),(11773,5,8),(11977,5,9),(11773,5,10),(11578,5,11),(11613,5,12),(5000,6,6),(10973,6,7),(11658,6,8),(11960,6,9),(12597,6,10),(11513,6,11),(11489,6,12),(0xef0a1,6,45),(5699,7,7),(11942,7,8),(11164,7,9),(12820,7,10),(11019,7,11),(10949,7,12),(5867,8,8),(12046,8,9),(11844,8,10),(11560,8,11),(11622,8,12),(4792,9,9),(12571,9,10),(10947,9,11),(10906,9,12),(0x280c12,9,45),(0xc2d6a,9,52),(5742,10,10),(11496,10,11),(11534,10,12),(6037,11,11),(12103,11,12),(6042,12,12),(0x3367f,13,49),(0x4a859,13,53),(0x1b7a8,17,51),(10001,19,29),(0x303a1,20,25),(14051,22,25),(1564,22,29),(0x6d3b4,22,51),(43558,23,51),(9994,24,51),(94273,25,29),(0xebfa4,25,36),(69269,25,45),(0x197c3,25,49),(696,26,45),(39539,27,29),(0x309d0,27,51),(0x34edf,28,51),(40591,29,31),(0x44a5c,29,39),(53,29,42),(6796,29,43),(61241,29,46),(0x4c830,29,53),(0x1ed10,31,51),(1460,32,43),(0x5b317,32,51),(0xa1be8,32,54),(0x2125e,33,51),(0x91255,35,47),(0x3896c4,35,49),(17885,37,43),(7415,38,39),(6916,38,49),(77909,39,39),(0x1c1de,39,45),(0x6765b,39,47),(0x4552b,39,48),(0xccbd3,39,51),(0xb022b,39,52),(16977,40,53),(35639,43,45),(48579,43,49),(48766,43,50),(88351,43,52),(48646,43,54),(0x2fc13,44,50),(0x691f8,44,52),(0x23a8b,44,54),(0xf5e55,45,45),(0x9df89,45,47),(0x61867,45,48),(0x29a4a,46,51),(0xc0c5d,48,52),(0x5273e,48,53),(0x3cbd01,49,51),(0x15363d,50,54),(0x25ace,51,54),(0x1528cc,52,54),(0xcb132,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(832,![16,-34,-18,0,-17,13,6,36,14,18,34,-40,-40]),(311,![3,4,-2,0,-3,2,39,4,6,-40,-6,-6,-6]),(741,![1,18,-2,0,-40,-4,29,29,-2,36,-27,12,13])]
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
theorem conclusion : AffineWireTree.Solves t1268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1268

namespace W113Vega13.C08.N1269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,16733,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,94597,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,41763,0x100101111200,[.raw 2 0x37dd57f 10 0x1310130012c06012f02]⟩,⟨2,95414,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x2efd7,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,33688,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020304013002]⟩,⟨2,78859,0x110210001111,[.raw 2 0x35f7f55 23 0x1af336432082b032a501f0a1b28160a1002ac11013502]⟩,⟨2,68070,0x110012001111,[.raw 2 0x35f7f55 8 0x130020304013502]⟩,⟨2,55935,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,36803,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,57374,0x110012000111,[.raw 2 0x35f7fd5 8 0x130020135020304]⟩,⟨2,88398,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x134012f012c060133020604]⟩,⟨2,0x1ca85,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,16848,0x110121001110,[.raw 2 0x35ddf57 12 0x1330206040134012f012c06]⟩,⟨2,5666,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1269.length) := [(5151,0,0),(10554,0,1),(10717,0,2),(10355,0,3),(9922,0,4),(10402,0,5),(10317,0,6),(10702,0,7),(10429,0,8),(10483,0,9),(10689,0,10),(9932,0,11),(9902,0,12),(5409,1,1),(10497,1,2),(10285,1,3),(11176,1,4),(10031,1,5),(10173,1,6),(9578,1,7),(10021,1,8),(9987,1,9),(9624,1,10),(11133,1,11),(11104,1,12),(0xafd6d,1,13),(46285,1,38),(0xbd17f,1,52),(5155,2,2),(10285,2,3),(11076,2,4),(10185,2,5),(10257,2,6),(9873,2,7),(10171,2,8),(10113,2,9),(9874,2,10),(10748,2,11),(10767,2,12),(5210,3,3),(10389,3,4),(10485,3,5),(10440,3,6),(10411,3,7),(10460,3,8),(10445,3,9),(10412,3,10),(0x3d7f4c,3,11),(10489,3,12),(75365,3,13),(0xda0ef,3,32),(0x6554a,3,35),(79320,3,40),(11976,3,43),(0x1538d3,3,44),(0x1a49d7,3,50),(0x1f3ed9,3,52),(5111,4,4),(10198,4,5),(10257,4,6),(10024,4,7),(10168,4,8),(10127,4,9),(10016,4,10),(10733,4,11),(10740,4,12),(5295,5,5),(10465,5,6),(10731,5,7),(10573,5,8),(10625,5,9),(10718,5,10),(10133,5,11),(10163,5,12),(5082,6,6),(10547,6,7),(10479,6,8),(10846,6,9),(10635,6,10),(10354,6,11),(10359,6,12),(0x19edc,6,29),(0x13efd6,6,52),(5584,7,7),(10744,7,8),(10851,7,9),(11145,7,10),(9564,7,11),(9588,7,12),(5294,8,8),(10673,8,9),(10764,8,10),(10120,8,11),(10096,8,12),(5146,9,9),(10801,9,10),(9978,9,11),(9947,9,12),(0x77c00,9,52),(5570,10,10),(9620,10,11),(9599,10,12),(5720,11,11),(11446,11,12),(5732,12,12),(0x42619,13,49),(0x5b6b3,17,51),(0x25661,20,45),(7465,21,51),(0x3119f,22,25),(5616,22,43),(0x81f3b,22,51),(0x52f08,24,45),(39755,24,51),(33761,25,28),(41757,25,29),(0xa267b,25,36),(53666,25,49),(0x1e1f2,25,52),(56085,26,45),(0x568ef,26,51),(30901,29,29),(0x9ef65,29,35),(0x5dc32,29,39),(19976,29,43),(0x277ca,29,45),(0x22a6f,29,48),(13557,29,52),(0x37b81,29,53),(0x95fc8,31,51),(0x51cc0,32,45),(0x6ddf8,32,51),(0x31dbd,34,45),(0x1dee5f,34,51),(8854,35,45),(0x1aebd7,35,47),(0x2bc99a,35,49),(0x143e4e,35,52),(29680,36,43),(0x2290f7,36,51),(0x2c765,39,39),(24319,39,45),(53079,39,47),(0x35943,39,52),(2089,40,43),(14067,43,45),(33424,43,47),(0x1943e,43,49),(46366,43,50),(73788,43,51),(58780,43,52),(0xc58f9,44,49),(0xa377b,44,50),(0x9e10e,44,52),(0x8d9be,45,45),(0x133bc2,45,47),(0x9bd02,45,49),(0x18e4c2,46,53),(0x39eb4,47,47),(0x2f1ce,48,52),(0x8c70f,49,51),(0xe9fe2,49,53),(0x55d2c,50,53),(0x6b28d,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(718,![15,-32,-18,0,-17,13,6,35,14,18,34,-40,-40]),(458,![3,4,-1,0,-1,3,37,2,5,-40,-4,-5,-7])]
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
theorem conclusion : AffineWireTree.Solves t1269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1269

namespace W113Vega13.C08.N1273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x8119729,0x1001100111200,[.raw 2 0x1f5f57f 8 0x131020904013002]⟩,⟨2,0x265481d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x3b3b3ff,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1310201360209020706]⟩,⟨2,0x14a613e,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13202013002]⟩,⟨2,0x585345,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x36a4f8e,0x1101001210001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,0x1ff7e1e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x44729d2,0x101101010021,[.raw 2 0x375ddfd 8 0x135020904012d02]⟩,⟨2,0x477e641,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x2fe14ff,0x111001020011,[.raw 2 0x357dff5 10 0x1360209040131020704]⟩,⟨2,0x1518b76,0x1000110121100,[.raw 2 0x1fd775f 10 0x1310207040136020904]⟩,⟨2,0x5004556,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020131020904]⟩,⟨2,0x63c7bf5,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xf9835b,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0xbd9097,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0xc6c9ba,0x111011020011,[.raw 2 0x3575ff5 10 0x1360209020706013102]⟩,⟨2,0x64cde6f,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013302]⟩,⟨2,0x54d869e,0x110001020011,[.raw 2 0x35fdff5 26 0x13602012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1273.length) := [(0xdbc9f,0,0),(0x1b73f3,0,1),(0x1b751d,0,2),(0x1b70c6,0,3),(0x1b6d02,0,4),(0x1b6d93,0,5),(0x1b74cc,0,6),(0x1b6e16,0,7),(0x1b6c8b,0,8),(0x1b7093,0,9),(0x1b70b8,0,10),(0x1b746f,0,11),(0x1b7081,0,12),(0xdb7db,1,1),(0x1b7290,1,2),(0x1b71b0,1,3),(0x1b7217,1,4),(0x1b6da2,1,5),(0x1b739b,1,6),(0x1b701d,1,7),(0x1b7184,1,8),(0x1b7044,1,9),(0x1b7167,1,10),(0x1b7480,1,11),(0x1b7260,1,12),(0xbdd5e87,1,54),(0xdb70f,2,2),(0x1b7096,2,3),(0x1b731d,2,4),(0x1b7260,2,5),(0x1b7387,2,6),(0x1b70cb,2,7),(0x1b7000,2,8),(0x1b78c4,2,9),(0x1b706b,2,10),(0x1b6ac6,2,11),(0x1b6e76,2,12),(0xdb8cb,3,3),(0x1b7178,3,4),(0x1b7233,3,5),(0x1b7118,3,6),(0xe6de52c7,3,7),(0x1b723b,3,8),(0x1b7239,3,9),(0x1b7241,3,10),(0xbe71b9c6,3,11),(0x1b70d4,3,12),(0xe68c77d,3,16),(0x2a02b989,3,35),(0x10284523,3,37),(0x82e4863,3,40),(0x595a2d,3,43),(0x52dced1e,3,45),(0x7cc4ba06,3,46),(0xaced99b,3,48),(0x3328ffc1,3,53),(0x3493e6d4,3,54),(0xdb960,4,4),(0x1b733d,4,5),(0x1b6eca,4,6),(0x1b7162,4,7),(0x1b7211,4,8),(0x1b71b1,4,9),(0x1b6f7c,4,10),(0x1b704b,4,11),(0x1b73bb,4,12),(0xdb9af,5,5),(0x1b6d1b,5,6),(0x1b73c3,5,7),(0x1b7446,5,8),(0x1b6e68,5,9),(0x1b71d5,5,10),(0x1b7234,5,11),(0x1b741e,5,12),(0xdbb2b,6,6),(0x1b6e50,6,7),(0x1b70f3,6,8),(0x1b7193,6,9),(0x1b7738,6,10),(0x1b712d,6,11),(0x1b6b2b,6,12),(0xdba6a,7,7),(0x1b743d,7,8),(0x1b6be3,7,9),(0x1b7304,7,10),(0x1b7421,7,11),(0x1b724f,7,12),(0xf1a6169,7,45),(0x1dafc120,7,49),(0x28eac905,7,51),(0xdba75,8,8),(0x1b6fe2,8,9),(0x1b71d1,8,10),(0x1b700e,8,11),(0x1b710c,8,12),(0xdb7de,9,9),(0x1b71ef,9,10),(0x1b72f4,9,11),(0x1b727e,9,12),(0xdba89,10,10),(0x1b6f4d,10,11),(0x1b6f33,10,12),(0xdbb61,11,11),(0x1b737c,11,12),(0x11907129,11,54),(0xdb9fa,12,12),(0x409202d,12,43),(0x9930f2f,12,46),(0x21b0fd,13,43),(0xd251dcb,13,51),(0x223e81e,13,54),(0x3e6c058,14,51),(0x44060ab,14,53),(0x3295243,14,54),(0x1bf04527,16,54),(0x20514ba,20,46),(0xdecaaea,22,54),(0x1bdf6bcd,24,50),(0x32ce4b,25,43),(0x1b47a69,29,44),(0x1e7251b0,29,54),(0x25e37d7b,31,54),(0x78b2685,34,45),(0xac62f7,35,40),(0x289f3841,35,47),(0x82f8d27,35,53),(0x3926079e,36,44),(0x986ebf6f,36,46),(0xba95c252,36,48),(0x7e44d,40,43),(0x61184,40,46),(0x3aa4b8,40,51),(0x17ab660,40,53),(0x2564222,43,51),(0xca49d2a,44,47),(0x1b66ef38,44,49),(0x24b1c882,44,50),(0x206b27d3,44,51),(0x34392252,44,53),(0x14961e63,45,46),(0x5b6e1b58,45,47),(0x19773711,45,50),(0xbbf93f1,46,47),(0x22eac53a,46,50),(0x69dd9d1,47,53),(0xfe09add,47,54),(0x6e3ab42,48,50),(0x12f645b,50,52),(0x126ddf76,50,53),(0x42c28d88,50,54),(0x12e2160b,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x94ece,![10,-16,32,10,-14,-18,24,-14,-18,-21,-25,35,40]),(0x2d7fa,![6,12,9,0,3,-3,-15,-23,-34,4,-33,38,40]),(64239,![40,-25,-19,0,-16,7,-4,31,1,-11,-6,10,12]),(0x542a8,![6,-28,40,0,8,-35,-24,-13,26,-38,12,21,-7]),(0x1922a81,![1,-2,0,0,4,-1,-1,0,1,2,-4,-3,0]),(0xcc804,![8,-24,4,0,37,-9,-6,1,11,20,-40,-31,3]),(6807,![40,-2,20,0,-17,-23,34,-22,-20,17,6,-12,-14]),(0xd896b,![10,3,3,0,-1,3,28,-17,-40,23,-23,-5,23]),(0x73c22,![40,-32,-25,0,-13,-2,17,33,15,17,1,-16,0]),(45346,![26,-13,23,0,8,-36,-6,-13,21,-15,-40,20,6]),(0xa7070,![12,23,-12,0,-26,-16,28,3,-7,-17,19,40,-6])]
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
theorem conclusion : AffineWireTree.Solves t1273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1273

namespace W113Vega13.C08.N1275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,42206,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x31373,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x4c7a9,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x1fa27,0x1101001210001,[.raw 2 0x177ddfd 10 0x1330132013006012702]⟩,⟨2,45216,0x1001210101100,[.raw 2 0x1f7775f 21 0x136023235322d012b012832240a201e1d0a0e6411]⟩,⟨2,73339,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,6510,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201320130012706]⟩,⟨2,42968,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13202013002]⟩,⟨2,44309,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,37816,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,31276,0x110110201110,[.raw 2 0x35d7f57 10 0x1320130012706013302]⟩,⟨2,31942,0x110201010011,[.raw 2 0x35fddf5 21 0x3235322d012b012832240a201e1d0a0e6411013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1275.length) := [(2155,0,0),(4687,0,1),(5143,0,2),(4663,0,3),(5378,0,4),(3845,0,5),(4594,0,6),(4877,0,7),(4834,0,8),(4809,0,9),(3801,0,10),(5378,0,11),(5071,0,12),(2032,1,1),(5072,1,2),(4707,1,3),(5267,1,4),(5142,1,5),(5243,1,6),(4442,1,7),(3923,1,8),(4766,1,9),(4986,1,10),(3787,1,11),(5356,1,12),(2125,2,2),(4725,2,3),(4912,2,4),(4837,2,5),(4297,2,6),(4636,2,7),(4753,2,8),(4405,2,9),(4872,2,10),(5059,2,11),(4441,2,12),(2410,3,3),(4660,3,4),(4799,3,5),(4800,3,6),(4803,3,7),(4812,3,8),(4781,3,9),(4815,3,10),(4802,3,11),(4798,3,12),(0x6c0ba,3,13),(0x2d98a,3,14),(0x2c374,3,20),(0x454d0,3,21),(0xacfaf,3,26),(74705,3,28),(0x60e9c,3,30),(0x4f6ea,3,33),(0x9a4c2,3,37),(33035,3,38),(5944,3,42),(0x29d15,3,45),(87877,3,48),(1838,4,4),(5068,4,5),(4908,4,6),(4612,4,7),(5170,4,8),(4839,4,9),(5143,4,10),(4124,4,11),(3698,4,12),(2509,5,5),(4461,5,6),(4669,5,7),(3952,5,8),(4348,5,9),(5052,5,10),(5019,5,11),(5678,5,12),(2046,6,6),(4931,6,7),(4944,6,8),(4417,6,9),(4587,6,10),(5748,6,11),(4753,6,12),(2439,7,7),(5077,7,8),(4985,7,9),(4640,7,10),(4775,7,11),(4611,7,12),(2770,8,8),(5232,8,9),(3787,8,10),(5266,8,11),(4667,8,12),(2386,9,9),(4350,9,10),(5483,9,11),(4579,9,12),(0xb323e,9,36),(18937,9,40),(0x706fb4,9,51),(2529,10,10),(4943,10,11),(5834,10,12),(1747,11,11),(4207,11,12),(56635,11,43),(2103,12,12),(0x41c39,12,43),(74583,13,51),(66892,24,50),(0x65414,24,51),(0x52a8e,24,54),(0x4376f,25,50),(0x25324,25,51),(62585,28,39),(492,29,29),(82895,29,31),(25390,29,36),(76700,29,39),(0x1d665,29,49),(0x25976,29,51),(93570,29,53),(0x3d5d1,29,54),(0x79bbf,31,48),(0x1a1079,35,36),(5510,35,40),(0x90a7c,35,52),(0x18bc03,35,53),(0x1b27d,36,46),(0xa294a,36,47),(10782,39,46),(0x7cc2b,39,47),(0x19290,39,49),(98882,39,50),(4339,40,43),(64377,40,44),(17385,40,46),(10445,40,48),(74185,43,49),(4568,43,50),(21340,43,51),(27248,43,52),(17920,43,53),(5520,43,54),(0x18ebf,43,55),(0x5a675,44,47),(0xb1388,44,51),(0xdad4c,44,52),(0x2400cd,44,53),(0x1183a1,44,54),(0x29d2b,44,55),(0x1ef0f3,45,50),(0x1453c4,45,51),(0x20493,45,52),(0x156492,45,54),(0x5216b,46,52),(0xc0514,46,53),(0x125414,48,51),(0x3f7e5,48,53),(0xd46e3,50,52),(0x1af92,51,55),(12991,52,53),(0x28b4f,52,54),(0x28418,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21147,![3,0,0,0,-4,2,2,0,1,1,2,-4,-3]),(374,![29,-5,1,0,-37,23,21,-4,13,12,24,-40,-32]),(67048,![2,-3,2,0,0,2,2,1,-3,-4,-2,3,-3]),(231,![13,40,-25,0,-17,2,-30,2,13,-18,11,31,-26]),(515,![22,-24,-6,0,6,-30,5,11,40,19,-34,15,-23])]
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
theorem conclusion : AffineWireTree.Solves t1275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1275

namespace W113Vega13.C08.N1276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x12210212fd32d5f12,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x3277c19700f94caac,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x207ab538bda871766,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x375f5374811251bc0,0x10110201100,[.raw 2 0x3dd7f5f 29 0x137020a350a330a3223230121011a041301120111050e020d19012319]⟩,⟨2,0x387b2e8ef810c08c2,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x1d834ad4be7682fa6,0x110201010011,[.raw 2 0x35fddf5 21 0x3235322d012b012832240a201e1d0a0e6411013602]⟩,⟨2,0x5677e79be7d1b274,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x23aa0071b9f210ea,0x101101010021,[.raw 2 0x375ddfd 10 0x135012f012c06012d02]⟩,⟨2,0x13a18e42e5c3f487e,0x1101201010011,[.raw 2 0x177ddf5 25 0x5360f350532052f041d02190211020e140c0a031415013702]⟩,⟨2,0x31e8f964059f3558,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x7496a114c45e42a2,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x72a1913e58b43e94,0x1101001210011,[.raw 2 0x177ddf5 29 0xa350a330a3223230121011a041301120111050e020d19012319013702]⟩,⟨2,0x160b507b2d1d69e10,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0xa30277cafc180490,0x210011000111,[.raw 2 0x3df5fd5 6 0x13002013202]⟩,⟨2,0x2e32ab53ee8688ac,0x110011000112,[.raw 2 0x35f5fd7 16 0x130020137013501330132012f02030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1276.length) := [(0x19b5bd034c220be570,3,13),(0xc362d97bcb14a1c9c,3,14),(0x11e027de98c6b8f888,3,16),(0x10dec1ac1eec8150c,3,18),(0x6395110704993c7f4,3,19),(0x18029b50fda061ff4,3,26),(0x16277d5931b96ba194,3,28),(0xd589a390c66807e78,3,30),(0x5182ce9c027d08ad4,3,35),(0xf6266ea43687a210,3,43),(0x1a97e7eb92ff76feb8,3,46),(0x183f38d4587c65d6f8,9,51),(0xbbb54e229ced1dee,12,46),(0x1fc1dde53ad4d29a2,13,49),(0x85548e827fb913ff0,13,53),(0x12c85dfb7c33b3ac2,13,55),(0x1bcc2e58201a555ca,14,47),(0x29fec60ba982b865c,14,52),(0xf3025eeba72dd34e,18,45),(0x5ff7ebed7088bcad2,18,53),(0x4285f2b7fac05ea82,19,53),(0x1892ed994c178b84,20,29),(0x46d339468c98b7ff2,20,45),(0x1fa07059bef51f890,22,29),(0x760ffe2570839499c,22,45),(0x385c0035cb30da83e,22,53),(0x89352c8609e608974,23,35),(0x8010b644e52b3c90,24,24),(0x3c5a52a26782ae7c,24,43),(0x4b4a94331e1cead5c,24,49),(0x79c8dc2f4fce2fabe,24,50),(0x28b627bef61531832,24,51),(0x253dab821d12af112,25,50),(0x253dab821d12af112,25,51),(0xacffd587ca39ff74,25,54),(0x697ffce5bd1bcb530,25,55),(0x1aa0158945dd464f2,26,51),(0x2f53974f6959b3110,26,53),(0x5451f35beefccf1a8,28,53),(0x1eb5c5906c2f49fb4,29,29),(0x28e7c5da2c8a8e6e,29,42),(0x31be3d10d26ce8a54,29,49),(0xeb527fbcfc263550,29,50),(0x6cf2a46f2560088ce,29,51),(0x721363c309e551a4,29,53),(0x804c9300812f0a6e8,29,54),(0xc458cdc9a63e9a2ec,29,55),(0x9bcaf2239979f0ed0,33,53),(0x2b6a9f8bc76480bd84,35,36),(0x195ba8f4d83c51b5e0,35,47),(0x143dd812124dc4e51e,35,53),(0x1277e25f84af16a594,35,54),(0xba58cdee9ccc7f11e,36,52),(0xaecc589c904759f,40,43),(0x2aaac797559a6300,40,52),(0x6a2d3f4e0c38015e,42,45),(0x3bc04f3db797dc6,43,43),(0x1c780b204c6efbc87,43,45),(0x2f56617aebfb22e9,43,49),(0x11dafd8463716091c,43,50),(0x4adbbb48734bbbec,43,55),(0xda6fd879ac492fa57,44,49),(0x1c4ac3ac4139e6c2e1,44,50),(0x7b99addffccdc2836,44,54),(0xbdd961333a96488d0,45,49),(0x1614895286d63b890f,45,50),(0xa7c28aa1d16b3d3c3,45,54),(0x5e4ea66f0b253111c,46,49),(0x875aff228415d80de,46,53),(0x12079cc48c085e05dd,47,51),(0x61d57e6fcc7b00817,48,51),(0x158b04b04d01658c1a,50,52),(0xc25897b21e4342a1,50,53),(0x33c0dc2a7db0181f9,52,52),(0x18eb62313585e8d9f9,52,55),(0xe551891a09707fd38,53,53),(0x1d692de4a997f34b46,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1276

namespace W113Vega13.C08.N1279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1d3cf6c133fecb3718762,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x1588890b22377a66bee3a,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020135022404]⟩,⟨2,0xc8e2b87f293e6b596058,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x40598b00a5a96588715e,0x1101001210001,[.raw 2 0x177ddfd 10 0x1330132013006012702]⟩,⟨2,0x49431c26a9536f6d9d14,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x295cc49959b8fe2169512,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131020a3605350534052c041d0419020d0a070a030f13]⟩,⟨2,0x8dcafcfa8f0c2bc61418,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x723adfa568ef75909282,0x100101111200,[.raw 2 0x37dd57f 10 0x1310130012c06012f02]⟩,⟨2,0x11c4ab1204341a6988c76,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x133020f360a2c0a27041e021d021c021a021808102313]⟩,⟨2,0x17ab0b4a97bdcb3b2bd76,0x110010000112,[.raw 2 0x35f7fd7 21 0x136020a330531021f021d0217021402120a030f11]⟩,⟨2,0xbef6e10633b7fd8f2f38,0x110010001112,[.raw 2 0x35f7f57 21 0x1360203040a330a24011d011b0118011401120a0f]⟩,⟨2,0xf615ad8173888f82361c,0x210010000111,[.raw 2 0x3df7fd5 8 0x136020132020604]⟩,⟨2,0x6f2bd3494c1575913cd0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013702]⟩,⟨2,0x59f25192d6406a1ba876,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xdbcae24c9d94a3c1e020,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020c04012c02]⟩,⟨2,0x1898f5db29abfb007582,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013702]⟩,⟨2,0xcfe4e8c8ef979b947da0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1f374cceca6f6d79c23c,0x110101021100,[.raw 2 0x35ddf5f 22 0x13402019636019632062b01290a1a78193c1402c50f]⟩,⟨2,0x1be5e763b5708050f238,0x1001010120011,[.raw 2 0x1f777f5 22 0x19636019632062b01290a1a78193c1402c50f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1279.length) := [(0x510b3e89681a1e8522930,3,22),(0x61fa388540d290ed6e874,3,33),(0x11e6f24e4417ab250e82a,3,38),(0x192f0cd846b960ca9e2ca,3,40),(0x169412515ff922265d5c,3,43),(0x6557172bd6f57d0081f8,12,43),(0x1ca82e56b5f615948a8c,13,43),(0x10b9de4f8d50c39acbde8,13,45),(0x1a5388738aab963fcf1a0,13,53),(0x4b2ccc0ed8dec47f36e2c,14,45),(0xf58d09a473d3e38a76a2,15,45),(0x31a64b80f83b55e8ebfa8,16,45),(0x21c46aa5460f267101fe4,16,54),(0xf586c9c5bb06ff9a5b0a,18,44),(0x2fbe4f36af9c8778477b0,19,44),(0x2b8676433da2e84b78d8c,20,20),(0x52c0160aa55941a4c928,20,29),(0x428acf6b6f749ee2d57a,20,43),(0x22a4ba68a8b3c2ea5e94,22,36),(0x8dc25dfaa6fb355c5906,22,55),(0x127973f4c6827885fada8,23,25),(0x669fc09f137988a1e868,23,29),(0x375354c097b085b08f160,23,39),(0x757406363a535714ff04,23,53),(0x15dc091cb78ed4cac504c,24,49),(0x2f9bcf139d6b59c6ad2ce,24,51),(0x152f56169efc04f4c7570,24,52),(0x1d514e8cbd9af841e5110,24,53),(0x7b7246bc2fcb644fec14,25,27),(0x260bb2931ac39c7c7efe,25,40),(0x12214830143fb27c4c6,25,42),(0x8e34ad0deaf304fb6c46,25,51),(0x46fbae73f3012de20aa78,26,36),(0x24f93c8e3b7fbde07fce6,26,45),(0x4a1eb52e3462bd61ba84,26,49),(0x352e9c840c723c7625e8,27,36),(0x1c46b19540d8f5df464f4,29,30),(0x352f1dbdea1df704cdbc,29,33),(0x18ec7554eb265990e184,29,38),(0x33f244130b5bab240e0a,29,40),(0xaf086d1ff5bbbad030c,29,41),(0xcf2313f498ee1f5dcc66,29,44),(0x8c9dc4d90f2f6f9eaa04,29,50),(0x1ce9be8ac87969573320,31,39),(0x7cc8817a6481e109a64,31,43),(0x22f85fab013df6a9229ca,31,44),(0x10e7ae84ce9c3291ef90c,31,48),(0x12aeec3e60b52ad8b7fc,31,51),(0x307a9f903f07e71f35732,31,54),(0x337d2d24cd0eec01c8ee4,32,44),(0x163e6d3e89a2ae357d194,32,55),(0xfddb5491f7d95c299e4,33,44),(0x3c4058f9a3eccffba516,36,43),(0x25fa38b854fb3523ccb8c,36,44),(0xc2680998180db53b7535e,36,54),(0x27a5b2994214f96ca8f4,37,43),(0x536ed9ccfca3f28bb7c,38,45),(0x1a6a5be26312996784f1,38,49),(0xc76f70e730b06428918,38,52),(0x59849f0fc89c7120cd9,39,42),(0xcfbabb18efbf96651c7,40,43),(0x24ad87013dc3c60b022b,42,44),(0x3d51bd06cb453ef961f8,43,50),(0xd02d23690cc88d0c9733,43,55),(0x911eedca8e273d2bfbfaf,45,50),(0xcd26cdd72c977d6ec807a,46,49),(0x5afcc33e92c6fea73b999,46,52),(0x3db4407b7e8347d24c715,46,55),(0x7e961dc533f40755f0d8,49,50),(0x203da63256b1ecc3e4b35,49,53),(0xd0a804e57f40af5a6639b,49,54),(0x2fe12e61cd551c64de9b,52,52),(0xf7281e98f481911c7d785,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1279

namespace W113Vega13.C08.N1280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,5112,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x222db,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x2c19f,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13102053719360a350a340f2c021f081d0a190218080d14032317]⟩,⟨2,46648,0x1001101111002,[.raw 2 0x1f5d57f 21 0xa330531021f021d0217021402120a030f11013602]⟩,⟨2,30745,0x210010000111,[.raw 2 0x3df7fd5 8 0x136020132020604]⟩,⟨2,0x1d8b8,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702013301320130020108]⟩,⟨2,0x1b853,0x110010000112,[.raw 2 0x35f7fd7 21 0x136020a330531021f021d0217021402120a030f11]⟩,⟨2,67350,0x110010000211,[.raw 2 0x35f7ff5 12 0x136020131012f012c020608]⟩,⟨2,47713,0x110010001112,[.raw 2 0x35f7f57 21 0x1360203040a330a24011d011b0118011401120a0f]⟩,⟨2,2896,0x1001101110002,[.raw 2 0x1f5d5ff 21 0xa330a24011d011b0118011401120a0f0136020304]⟩,⟨2,61354,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,69438,0x1101001210001,[.raw 2 0x177ddfd 10 0x1330132013006012702]⟩,⟨2,53157,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020c04012c02]⟩,⟨2,21864,0x1101001210011,[.raw 2 0x177ddf5 12 0x13301320130020108013702]⟩,⟨2,11774,0x110101021100,[.raw 2 0x35ddf5f 22 0x13402019636019632062b01290a1a78193c1402c50f]⟩,⟨2,8509,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x133020f360a2c0a27041e021d021c021a021808102313]⟩,⟨2,386,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,18680,0x1001010120011,[.raw 2 0x1f777f5 22 0x19636019632062b01290a1a78193c1402c50f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1280.length) := [(2733,0,0),(5219,0,1),(4707,0,2),(5225,0,3),(5236,0,4),(5182,0,5),(4922,0,6),(5337,0,7),(4658,0,8),(5213,0,9),(5017,0,10),(4923,0,11),(5472,0,12),(0x257080,1,1),(5167,1,2),(5095,1,3),(5303,1,4),(4924,1,5),(4967,1,6),(4973,1,7),(5095,1,8),(4978,1,9),(4910,1,10),(5238,1,11),(5336,1,12),(0xa0477,1,47),(0x1da8c3,1,50),(0xb7adc,1,51),(2883,2,2),(5102,2,3),(5125,2,4),(4922,2,5),(5027,2,6),(4658,2,7),(5747,2,8),(4788,2,9),(4981,2,10),(5352,2,11),(4995,2,12),(2511,3,3),(5201,3,4),(5062,3,5),(5106,3,6),(5112,3,7),(5045,3,8),(5072,3,9),(5081,3,10),(0x402e1,3,11),(5099,3,12),(0x1a1fb4,3,13),(0x7820f,3,18),(0xf5085,3,30),(0xc3c55,3,35),(15714,3,40),(0x1d890,3,43),(0x6528d,3,45),(0xcf0e8,3,50),(0x2d7ce,3,52),(2694,4,4),(4880,4,5),(4628,4,6),(5159,4,7),(5206,4,8),(4989,4,9),(4973,4,10),(4737,4,11),(5512,4,12),(2687,5,5),(5470,5,6),(5252,5,7),(4732,5,8),(5287,5,9),(5264,5,10),(5275,5,11),(4879,5,12),(2804,6,6),(5175,6,7),(4896,6,8),(5347,6,9),(5301,6,10),(5441,6,11),(4852,6,12),(2688,7,7),(4884,7,8),(5331,7,9),(5185,7,10),(4820,7,11),(5083,7,12),(0x3691d,7,29),(3053,8,8),(4895,8,9),(5260,8,10),(4850,8,11),(4693,8,12),(2672,9,9),(5271,9,10),(5033,9,11),(4968,9,12),(2632,10,10),(4968,10,11),(4814,10,12),(2983,11,11),(5191,11,12),(2817,12,12),(0x5c514,12,44),(0x1e9f5c,12,54),(0x236dd,13,29),(3590,13,43),(0x44d3e,13,45),(0x93f3c,13,51),(46861,13,55),(5287,20,29),(2768,20,43),(0x713df,20,44),(0x71adf,20,45),(26647,24,29),(0xaae85,24,45),(0x1b923,24,49),(0x1b283,25,25),(0xa5c7d,25,36),(50276,29,30),(84193,29,31),(0xa9260,29,36),(66432,29,37),(55995,29,39),(0x59657,29,44),(0x2afd8,29,50),(0x3270b,29,54),(0x35de3,29,55),(9074,31,45),(0x180dd3,35,36),(0x1a10b,36,43),(0x1dd976,36,44),(0x1d4aac,36,45),(0x8200f,36,52),(0x3baec,36,53),(0x12cb9e,36,54),(12808,37,43),(14348,37,44),(29436,42,44),(58756,43,50),(0xa2640,44,44),(0x129f6c,44,49),(0x6ac27,44,51),(0x314e7,44,52),(0x8e5c3,45,47),(0x9ace9,45,50),(0x8b8d7,45,52),(0x4c023,45,54),(0x7b556,45,55),(0x3a98d,49,52),(15834,49,54),(0xec8e0,50,51),(0x52957,50,52),(0x6798f,51,54),(0x1f923,52,55),(0x31067,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9397,![2,2,3,0,-4,1,1,-4,0,0,-3,3,1]),(0x1957a,![3,0,-4,0,0,0,2,0,-1,4,-1,1,-2]),(2438,![0,10,13,0,-7,3,5,-17,-20,-9,-16,40,16]),(992,![28,-2,-34,0,8,8,1,16,-40,11,-4,-6,15]),(77,![14,20,8,0,39,-33,-40,-7,11,-20,-20,-17,34])]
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
theorem conclusion : AffineWireTree.Solves t1280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1280

namespace W113Vega13.C08.N1284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x195128d18cb25c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x131020904013002]⟩,⟨2,0x1c86230ebde47dc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x4907e212f4cdac,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0xf14ae5e2755ff8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x8d8a0093d69a10,0x1101001210001,[.raw 2 0x177ddfd 10 0x1330132013006012702]⟩,⟨2,0xfc8056bd49cdc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,0x55fabc39da4bc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x35cacef118ad88,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x2dcab5fafd4a0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2ae02bf8bdc64c,0x110110001112,[.raw 2 0x35d7f57 21 0x23371432012b1e240a1f081b081402103c11013302]⟩,⟨2,0x1fba92e899d07c,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a22041e021d021802100f0d013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1284.length) := [(0x2b3a5661272d6c4,1,50),(0x6a7177058291cb4,9,51),(0x4f751bb3434fd90,12,44),(0xdc88b243df80bc,12,55),(0x54c65aabcf08ac,13,44),(0x512e57c44b426d0,13,45),(0x23aae8003842ec,13,50),(0xdb631e005cdc0,13,52),(0x8b32ef29edc278,13,54),(0xc8920b817c55a0,13,57),(0x56931c5f31a050,14,55),(0x2d848cf27e04844,14,57),(0x301b4d876dc465c,16,57),(0xfdcfa14d317b0,19,29),(0x3c22a0fa410808,20,35),(0x4d6c218d7d948,23,29),(0x317b2666c484758,24,36),(0x47def6ce7ec098,24,39),(0x57c13f3358580,24,46),(0xd17e47806ec220,24,50),(0x28962d3af2758,25,25),(0x4d744f761ce3ff0,25,36),(0x6db18f002e6e0,25,37),(0x911174a8b47138,25,45),(0x10cde50ac6fd928,25,50),(0x7d87dc97bccd38,25,51),(0x940961f5bb48e8,25,57),(0x13113a32f695970,27,35),(0x218b81f3d1688,29,29),(0x2f0d501f737908,29,30),(0x26ab5dba10d1048,29,36),(0xe131ca3756b5ac,29,39),(0x14fe4cf85a218,29,40),(0x46ad6d1f62b40,29,41),(0x3071f2e9fadc4,29,42),(0x84340c80542b7c,29,44),(0x99f63306654b6c,29,46),(0xd2c3bd8acf3b0c,29,50),(0x2bc58683833a60,29,56),(0x2ed4d37f04e8bc,31,55),(0x2dc11a46810548,31,57),(0x127ef25a62e5430,35,47),(0x6bf8c5fa9ef0e88,35,56),(0x7e4a2a621437aa,36,43),(0xb7de38a068429a0,36,44),(0x13ddb5ed7376ae0,36,45),(0xc374f94708ff510,36,52),(0xa07e50dc9a4e340,36,55),(0x1ebbb00b0ca7728,37,44),(0x10f28d2dca2ea12,37,57),(0x82a9dfd44dd5c2c,39,39),(0x17005906a448ba,39,43),(0xaf5c87fc338232,39,51),(0x39b210fb6c2df50,39,53),(0xd5f9ebc7d83be,40,55),(0x15f04fccd6160,42,53),(0x580f5254d67f5,43,43),(0x39509b53e0f6cd,43,45),(0x9e537f67a6d28f,43,50),(0xbb7769c401f4f3,43,54),(0x1a6a68f6471a47a,44,47),(0x53f2d97c6e07d2c,44,49),(0x54290f40b8c8750,44,50),(0xad3a5ef7dcc2f40,44,54),(0x138d70afe708a36,45,45),(0xf82c37efc5d5324,45,49),(0xb58195fcdf690ce,45,50),(0x64003d85c25e24c,45,54),(0x2e319a4e43b9600,46,50),(0x105562c4e99b84,47,51),(0x46e10dd1a0997a8,50,52),(0x19f5472df0a63d2,51,53),(0x14914ad008b4a,52,52),(0xb19bb8714e961c,52,55),(0x15891c970d0f2bc,52,56),(0x21d1562d59cc8e2,53,54),(0xd55179462dbaf4,53,56),(0x3abe186b7f13db6,54,57),(0x19c5b9eaf2963e0,55,56),(0x1d1dc8b66a7c866,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1284

namespace W113Vega13.C08.N1286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x6b5a5c5f419c065eff532,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x16fb7cb5faff51099ebda,0x2101001010011,[.raw 2 0x377ddf5 8 0x13a020135022404]⟩,⟨2,0x1a4616f8fe6ccfbb45180,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x55b3f654df2a082a2ad7e,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x18966d3771b8b68280820,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x19c42f21e3a6c1547cd02,0x110112001110,[.raw 2 0x35d7f57 10 0x1390138012d06013302]⟩,⟨2,0x2948fbf27b0fb17fee16c,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x1330201390138012d06]⟩,⟨2,0x59336f805e9e7130aa6c,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x1330205391e37192e052c012905270a220a1e0a1402104115]⟩,⟨2,0x422ff57a93d662431f864,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13102193932371935192c012b0126141d14190a0d4b13]⟩,⟨2,0x6a90edd2416ea55113e5e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,0x17ae4fa1569eaae103ce,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013a02]⟩,⟨2,0x12b335ae353f2a7881f86,0x2010110101100,[.raw 2 0x3dd775f 8 0x135022404013a02]⟩,⟨2,0x2923bb69499d1a917428,0x1101000211001,[.raw 2 0x177fd7d 14 0x137013301320601390133012706]⟩,⟨2,0x17b339b2bc7d4f1b909a6,0x1001000111201,[.raw 2 0x1f7f57d 14 0x1380133012f012e012d0a013902]⟩,⟨2,0x364cba0f38eee9b4c6d92,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2327bedf67ace3e5bfb0,0x101101011002,[.raw 2 0x375dd7f 11 0x13802192d012b012a1907]⟩,⟨2,0xdfb98896e8dc902060ca,0x111011020011,[.raw 2 0x3575ff5 23 0x193932371935192c012b0126141d14190a0d4b13013102]⟩,⟨2,0x1ac0a57727b607362c0fc,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x24484439442ad00c5778,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x6a47c0e03f8abb67e098,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x227e273e839fe0c2c0d24,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x630e8f66ca3f435972fc,0x2100101010011,[.raw 2 0x37dddf5 8 0x13a022404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1286.length) := [(0x46a53a3e9c4916b72824,3,40),(0x8ed03fa56804f28282a2,13,43),(0xb22380399738e11a7e97c,13,45),(0x8dc42d1fbf54fa1f098e,14,43),(0x3f78244a1e20d24f8f3a,15,43),(0x986853a316c173f7d1ca,16,43),(0x3dada19e2896847f43128,16,45),(0x3bffa0a3405962e19b570,16,58),(0x1d5aa44b5cdb132fbb260,18,25),(0x7343b076e8388c6db5ec,18,29),(0x107b9ca1f73bde6c0ce48,19,58),(0x262be9b2cf8e918cb3a0,20,20),(0xf3979472a0e2b05857eb2,20,45),(0x7537a46272d9667f88c9e,20,47),(0x42fa3934dbcf832bf6ad6,20,53),(0x23da40f7aecaa8cc07330,22,25),(0x4250afed06436464af374,22,45),(0x57a84675ce4c652e06ea4,22,47),(0x322bdecd11ce0aab65258,22,54),(0x104ae55d3507717843d28,23,25),(0x4abc2a9befc6630abd7f4,23,29),(0x1882a027aae305223d3ac,23,53),(0x5e2a1401f22ddb2fb7c,24,43),(0x43f082d7dcb5d6b146696,24,45),(0x3aae388b3013b9ed2dd60,24,49),(0x88118fae1fa4cb8e5b18,24,51),(0x17b33735ad51f504901c,25,28),(0x40fe1226db6bdf2ae57e,25,43),(0xb5f25df2c9e22a7f44e4,25,56),(0x388ee7fb3290247f80b4,26,43),(0x127e660dcd6a1c4168b8e,26,51),(0x513465accf9d34696a516,27,57),(0x14011304de5ee3483d9d8,28,29),(0xaca06a36541212e4c9180,28,54),(0x1a32b32aae6d158b5bb8,29,29),(0x16c621426661695d858bc,29,30),(0x26483a7a8c4e5c41cf558,29,32),(0x1d5206c383dc20f6b4cc,29,40),(0x11fafe2ac6c95bfd38ddc,29,44),(0x51fde030089c4f2bf02f6,29,54),(0x81f65226a56e08c104e74,30,57),(0x18398f2da8ca766ef6bd08,31,55),(0x33028a27eac6e93a2abf4,32,44),(0x33ceffc55bdc797656a96,32,46),(0x7dade01037ccbfce930d6,32,58),(0x5be0c7e670e6f331e1eee,33,55),(0x1e2306a43c75a6226aca,38,52),(0x1dcd6a2cef38914428e77,38,55),(0xe3d2f9e77b849520d9a5,39,40),(0x3e1a7e27d8c5ee48f71b,39,42),(0x1da6deefa600c1e233af,40,43),(0x50f2c00c02c05265bf56,40,44),(0x25aa36563bb16f61a108,40,53),(0xc30cd8faae31f674e850,40,54),(0x455f7aff896f3166468c,40,56),(0x40094a9c8270581fa0ab,41,44),(0xc10d87a7031631ccacb1,41,55),(0x1ec94e2d4e01e5f44f5,41,56),(0x24b78363a1514d1da50,43,43),(0x1bd04ca31663e2a8c17f6,43,50),(0xcc4ff69edcefb560be2a,43,55),(0x10b0f6ad87dcd78f78213,43,58),(0xd5290c0f6e02ebe211e00,44,54),(0x1d18fa700e865a4fda7d8c,45,50),(0x25da1f28f50ab425dbfebd,46,49),(0xa524e3aedc2325ab15351,46,52),(0x13d627e60509c1dc20155d,50,52),(0x18cd3ddd1f270ffaf1af17,50,58),(0x977bba9b434d26cef91c5,53,54),(0x19a0f19ded6f6b8701dd9b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1286

namespace W113Vega13.C08.N1287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,23865,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,17413,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,37844,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x2cc91,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x1ffcd,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13102193932371935192c012b0126141d14190a0d4b13]⟩,⟨2,82060,0x110010001112,[.raw 2 0x35f7f57 11 0x137021936012b012a1907]⟩,⟨2,45914,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x22701,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,0x1f5df,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13a020133020b020106]⟩,⟨2,48113,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,19213,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,24601,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,92707,0x1101001210001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,24272,0x1101001210011,[.raw 2 0x177ddf5 10 0x133020b020106013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1287.length) := [(3583,0,0),(8719,0,1),(5461,0,2),(5709,0,3),(6422,0,4),(6657,0,5),(7665,0,6),(6555,0,7),(6249,0,8),(7828,0,9),(8224,0,10),(6582,0,11),(6935,0,12),(0x189032,1,1),(6875,1,2),(5691,1,3),(8133,1,4),(6538,1,5),(5330,1,6),(6921,1,7),(5539,1,8),(6061,1,9),(5543,1,10),(5635,1,11),(7841,1,12),(56288,1,13),(0x42eda,1,14),(0x40ff8,1,25),(0x2f2fb,1,35),(0x2a32db,1,50),(0xcc65c,1,55),(0xc7274,1,57),(3857,2,2),(6897,2,3),(6112,2,4),(7066,2,5),(7100,2,6),(6434,2,7),(7646,2,8),(6652,2,9),(6569,2,10),(8023,2,11),(6457,2,12),(4190,3,3),(6200,3,4),(6915,3,5),(7620,3,6),(6719,3,7),(7306,3,8),(6872,3,9),(7323,3,10),(7511,3,11),(6418,3,12),(0x72cbe,3,13),(0x1afa9,3,43),(3085,4,4),(6802,4,5),(7739,4,6),(6432,4,7),(6795,4,8),(7618,4,9),(7900,4,10),(7176,4,11),(6666,4,12),(3423,5,5),(6630,5,6),(6792,5,7),(6919,5,8),(6619,5,9),(6521,5,10),(6889,5,11),(6785,5,12),(3060,6,6),(6790,6,7),(6068,6,8),(5989,6,9),(5833,6,10),(6413,6,11),(7434,6,12),(3779,7,7),(7483,7,8),(7245,7,9),(7425,7,10),(6151,7,11),(5921,7,12),(3945,8,8),(6322,8,9),(6024,8,10),(6570,8,11),(5951,8,12),(3220,9,9),(6237,9,10),(5781,9,11),(6981,9,12),(3054,10,10),(5482,10,11),(7187,10,12),(3868,11,11),(7449,11,12),(3840,12,12),(76457,12,29),(0x7bf82,12,35),(0xbc0db,12,55),(19956,13,39),(6909,13,43),(0x36d06,13,51),(0x64faf,13,55),(75084,15,45),(0x3713e,16,55),(0x1bbec,19,55),(73769,21,55),(43809,22,55),(38617,23,29),(0x22f1d,24,29),(0x13cb01,24,45),(34652,25,25),(71691,25,29),(0xb9f21,25,36),(0xca50e,25,51),(0x19948,25,55),(11356,29,31),(0xe88bd,29,36),(18316,29,43),(35772,29,45),(68264,29,47),(0x1acd7,29,49),(0x6e196,29,58),(0x542d6,31,55),(0x27c314,35,36),(91598,35,47),(0x145e60,35,50),(0xff8c8,35,56),(71133,36,43),(0x1da4f4,36,44),(0x7ce8e,36,45),(0xb060a,36,52),(0x677e7,36,55),(0x1075c5,39,45),(31762,43,45),(11598,43,47),(0x1b97c,43,50),(26895,43,54),(72060,43,57),(39516,43,58),(0x3ff3a,44,47),(0x37a6e,44,50),(0x3ed63,44,54),(0xdc34c,44,56),(0x21c69,44,57),(0x2f46f,45,45),(54512,45,49),(0x77fec,45,52),(0x20d65,45,57),(0x4ce0a,45,58),(0x26cdb,49,52),(30997,49,57),(0x8f76c,50,51),(0x48101,50,52),(0x142618,50,54),(0x1255e7,51,55),(0x1c24f,52,58),(0x54f4b,53,58),(0x6625a,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(546,![22,35,-8,-40,8,-2,-14,2,-11,4,-3,-17,7]),(1229,![7,-10,-22,4,-1,-3,-7,35,18,15,19,-40,-30]),(1563,![31,12,-34,4,11,-7,15,-9,-40,10,22,-13,26]),(1456,![33,-39,14,9,33,-5,-36,10,-16,-27,-40,-23,14])]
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
theorem conclusion : AffineWireTree.Solves t1287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1287

namespace W113Vega13.C08.N1290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4699d8754157567f2c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0xa720b51206877e5eba,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x53e3ca14d2e40c1c3c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x616490e787b382a04,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x385df114335d799696,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,0x12fa5dfb5e09c73422,0x1001000111002,[.raw 2 0x1f7f57f 17 0x13a0219311e3001290a240a1f0c1b3c0d]⟩,⟨2,0x25d73b8f14ed46a8ce,0x1101001210001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,0x1daf3031e68ddbfdec,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x557990a8214809828,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020133020b04]⟩,⟨2,0x44f15662a1448f5a8c,0x110110201110,[.raw 2 0x35d7f57 25 0x5381e37192e0a2c01290a27081e021b081404104115013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1290.length) := [(0x30d950bfbfff1dc714,1,13),(0x510598ad00118de9058,1,50),(0x226bfc4876f0ceede,13,43),(0x1266f88ebd23984c512,13,45),(0x10a9d98656ee855f98,13,49),(0x31e9d6549c6530f1f4,13,50),(0x6e306976ef4c714cb4,13,54),(0x46ccb187a7f5dcad04,13,57),(0x98dc019aff3eb9fb0,14,51),(0xf1f2145cc5f4abb412,14,58),(0xe6ed0971d7a02c97ce,16,52),(0x1000ae396c928193616,16,55),(0xd74f312ce687de69d8,16,56),(0x5d376dece6b26409a0,19,55),(0xb022dc82652909a20c,19,56),(0x2d593479632f77b58e,20,44),(0x1fd9e9658d86cef502,20,56),(0xbb6a9a69dc9df149c0,23,44),(0x186ca85fdfff8ee38a,23,53),(0x952c9cebd7609554c,24,24),(0x12afd30ef54cfbc6ac,24,29),(0x25d19ddfb9eab679d4,24,39),(0xbc3264da2fcf80840,24,43),(0x727214a3db5862798,24,44),(0x2247dcd43f434c931e,24,46),(0x1ccdf1c7b0a4013008,24,52),(0x1da67cfaae3515fcf2e,24,56),(0x809e56ce88e59a722c,24,58),(0x177d7d9969ea54293c,25,29),(0xa47145321aabd79580,25,36),(0x6d106305c906cac24e,25,50),(0x252eb6027cc132ade4,25,54),(0x82c063905c780c0a7e,25,58),(0x3085f3db95c2b21ef6,26,50),(0x86c91e6f0bda27dfa8,26,56),(0x2bd1ae0618ba49a6b8,27,53),(0x2c601ac31b9c7a476c,29,29),(0x47a69c41fbcb204e8,29,38),(0x9870da5811c056373c,29,39),(0x71d0d3b1ad3729106,29,41),(0x3148d9e4b2a81ea8,29,43),(0x109248abf1260ee23e4,29,44),(0x12ba5d36117575053d2,29,46),(0x92e03a631ca51c5840,29,56),(0x69881fe0c96aa28f2,30,57),(0x99b8201d266c824570,32,57),(0x14c1cfda8fde65e232,33,55),(0x56d5399f2623958f64,36,43),(0xfa47ae1145b12cfbd4,36,52),(0x11bcdc7f28849586a80,36,55),(0x5077c557f6cb3999d,38,54),(0x253b8ed511f2177bdce,39,39),(0x1102a42ce7f711cfc4,39,40),(0x91690076f0c1f625b,39,43),(0x24b42254ce40c11471,39,53),(0xfef56e6f4a3e4a7,40,43),(0x1822a5faee057ea2a6,40,44),(0x37b870125b7445dca,40,54),(0xd835e18d14fa63be6,40,58),(0x5e9299493dd246c15,41,44),(0xa5e1fd8016ee78c43,41,55),(0x8766491f81e3b09d5,41,58),(0x40803fc202dfa92eb,42,44),(0x7a68ad9cca90cfe17,42,58),(0x10b35fd279f4653a8,43,43),(0x101de42e628f15e2cb,43,50),(0x60ad32c9d7b5a27c3,43,52),(0x41b4882debe48cb316,43,54),(0x78c3b84b8bcb00004,43,56),(0x403133f5341b6a448a,43,57),(0x8af4e3e547be360d5db,44,49),(0xe139708192f2745d,44,57),(0x336288b0f6fe0932023,45,49),(0x1f1598e8773d746407b,45,50),(0x416f689d364c48aa425,45,54),(0x295cb5c0bbc47c94c02,45,57),(0x29a89fcfd9544d6efc,46,49),(0xd9e120bdbe62af3916,46,50),(0x36ec4cb2eabd0cfc711,50,52),(0x4b706ba5d868f7bb6f1,50,58),(0xb7808ea269400dde92,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1290

namespace W113Vega13.C08.N1291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,25140,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x3ee97,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,57106,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x421a8,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13102193a32371935192c012b0126141d14190a0d4b13]⟩,⟨2,35110,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,67002,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,6128,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0x227d4,0x1101001210001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,6506,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013802]⟩,⟨2,51566,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,81729,0x110110201110,[.raw 2 0x35d7f57 25 0x5381e37192e0a2c01290a27081e021b081404104115013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1291.length) := [(3672,0,0),(6663,0,1),(6495,0,2),(6989,0,3),(6927,0,4),(7295,0,5),(7711,0,6),(7263,0,7),(6418,0,8),(6974,0,9),(7316,0,10),(7077,0,11),(6964,0,12),(3652,1,1),(8279,1,2),(7099,1,3),(6852,1,4),(6777,1,5),(7520,1,6),(5804,1,7),(6592,1,8),(6493,1,9),(6211,1,10),(8236,1,11),(8317,1,12),(6133,1,13),(37427,1,40),(0xf6936,1,50),(0x1c537,1,53),(0x28be37,1,56),(3708,2,2),(7086,2,3),(7542,2,4),(6629,2,5),(5164,2,6),(7041,2,7),(8011,2,8),(8098,2,9),(6550,2,10),(6825,2,11),(6932,2,12),(0xb57c1,2,55),(0xb591a,2,56),(3511,3,3),(6982,3,4),(7009,3,5),(7016,3,6),(7025,3,7),(7017,3,8),(7016,3,9),(7020,3,10),(6989,3,11),(7014,3,12),(57770,3,43),(0x23be84,3,50),(3449,4,4),(6826,4,5),(7564,4,6),(6446,4,7),(6851,4,8),(6543,4,9),(6817,4,10),(7678,4,11),(7535,4,12),(3671,5,5),(7660,5,6),(7262,5,7),(6425,5,8),(6880,5,9),(7240,5,10),(6907,5,11),(6925,5,12),(3178,6,6),(8540,6,7),(6679,6,8),(8445,6,9),(7589,6,10),(5780,6,11),(5773,6,12),(3514,7,7),(6539,7,8),(5816,7,9),(7554,7,10),(6989,7,11),(7009,7,12),(4178,8,8),(6284,8,9),(7004,8,10),(7077,8,11),(7118,8,12),(2883,9,9),(6532,9,10),(8207,9,11),(8225,9,12),(3838,10,10),(6457,10,11),(6441,10,12),(3569,11,11),(7112,11,12),(3562,12,12),(45818,13,29),(3525,13,43),(52269,13,55),(0x95e5e,13,57),(0x1aeb3,15,55),(0x5c286,16,55),(72843,20,56),(0x6badd,24,45),(75982,24,55),(0x45038,24,56),(45386,25,25),(0x2a335,25,29),(0x4cb7e,25,36),(0x22003,25,39),(2160,25,40),(9413,25,43),(57218,25,57),(91958,26,55),(0x1914a,29,29),(0x4f40b,29,36),(0x208a1,29,39),(13448,29,40),(0x8f5c7,29,44),(0xa4935,29,45),(0x5e6b5,29,50),(0x40fe1,29,55),(0x45f22,29,57),(0x721f6,29,58),(25343,32,57),(77920,33,55),(0x341aaa,35,50),(0x1a0b15,35,57),(0x210b85,35,58),(84637,36,43),(0x126128,36,44),(60247,36,51),(0x98af9,36,53),(0x333afd,36,55),(18260,37,43),(0x25b77,39,45),(0x5520f,39,52),(0xb0d14,39,53),(0x7e572,39,54),(0x3bdb3,39,58),(2356,40,51),(20397,43,50),(9081,43,57),(807,43,58),(0x31ca2,44,49),(0x1330e9,44,50),(0x16d109,44,57),(0x126c84,44,58),(0x1365ab,45,57),(0x3e562,45,58),(0x4a0ac,46,52),(0x234fc,46,55),(0xac8f4,46,56),(0xfec9d,47,55),(0x58d19,47,56),(0x83116,49,56),(0x13c82d,50,51),(0x653cb,50,52),(0x57088,53,57),(0x8ac78,55,58),(0x312ad,56,56),(0xed467,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(452,![10,-24,-36,0,-1,10,-6,40,15,4,32,-40,-40]),(5,![0,12,-9,0,18,0,-8,24,19,6,8,-40,-40]),(274,![19,0,-29,0,-5,19,40,13,-39,0,11,-6,-6]),(523,![7,12,-38,0,15,7,-38,40,18,36,17,-39,-39]),(4854,![17,-2,-21,0,0,17,20,9,-40,7,1,2,2])]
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
theorem conclusion : AffineWireTree.Solves t1291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1291

namespace W113Vega13.C08.N1292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x17792a6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x7d276bf,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x10fa3db1,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,0xd82058e,0x1000100121100,[.raw 2 0x1fdf75f 21 0x1310205390a3705350534041d0419020d0a070f11]⟩,⟨2,0x40ff973,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201330132013006]⟩,⟨2,0x13a46b1,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩,⟨2,0x6cc35c,0x1210010001111,[.raw 2 0x1df7f55 8 0x137020c04013902]⟩,⟨2,0x14ffdb8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x29fb54b,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013802]⟩,⟨2,0x2a63f32,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x6640264,0x1101001210001,[.raw 2 0x177ddfd 10 0x1330132013006012702]⟩,⟨2,0x1238545,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x133020104013901370135022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1292.length) := [(0xe2ce4,0,0),(0x1c54b6,0,1),(0x1c6097,0,2),(0x1c5a36,0,3),(0x1c5b41,0,4),(0x1c57de,0,5),(0x1c56e5,0,6),(0x1c57cd,0,7),(0x1c5bb0,0,8),(0x1c5595,0,9),(0x1c5818,0,10),(0x1c5afd,0,11),(0x1c5ba4,0,12),(0xe2a78,1,1),(0x1c5de6,1,2),(0x1c59f7,1,3),(0x1c566c,1,4),(0x1c5d11,1,5),(0x1c5bbb,1,6),(0x1c58a6,1,7),(0x1c5c9d,1,8),(0x1c5912,1,9),(0x1c5cea,1,10),(0x1c5d05,1,11),(0x1c55c5,1,12),(0x8eed97,1,24),(0xd481a2,1,29),(0x119d2875,1,50),(0x1882a473,1,53),(0x76aa2f51,1,56),(0xe293c,2,2),(0x1c59d9,2,3),(0x1c5dc4,2,4),(0x1c5865,2,5),(0x1c58ba,2,6),(0x1c5fb9,2,7),(0x1c57fc,2,8),(0x1c5cc6,2,9),(0x1c59fd,2,10),(0x1c53f4,2,11),(0x1c5b62,2,12),(0xe2d01,3,3),(0x1c5a89,3,4),(0x1c5a46,3,5),(0x1c5a19,3,6),(0x1c59f2,3,7),(0x1c5a19,3,8),(0x1c5a37,3,9),(0x1c59ea,3,10),(0x1c59f5,3,11),(0x1c5a2d,3,12),(0x248deba,3,43),(0xc2768fa,3,45),(0x21e85af0,3,47),(0x5467505f,3,50),(0x2831bec9,3,52),(0xe2c3d,4,4),(0x1c5a63,4,5),(0x1c5b5e,4,6),(0x1c5a1c,4,7),(0x1c588f,4,8),(0x1c57cc,4,9),(0x1c57d7,4,10),(0x1c5b08,4,11),(0x1c5add,4,12),(0xe2cd5,5,5),(0x1c597d,5,6),(0x1c5a20,5,7),(0x1c5caf,5,8),(0x1c5bb7,5,9),(0x1c5ca2,5,10),(0x1c59bb,5,11),(0x1c5935,5,12),(0xe2b5d,6,6),(0x1c59ec,6,7),(0x1c5e4d,6,8),(0x1c5b98,6,9),(0x1c5d9b,6,10),(0x1c5992,6,11),(0x1c5805,6,12),(0xe2959,7,7),(0x1c576e,7,8),(0x1c56be,7,9),(0x1c572d,7,10),(0x1c6178,7,11),(0x1c5fa9,7,12),(0x2ec6408e,7,29),(0xe162820,7,51),(0xe2981,8,8),(0x1c5b3d,8,9),(0x1c57ac,8,10),(0x1c5fb9,8,11),(0x1c5eb3,8,12),(0xe2c96,9,9),(0x1c5b83,9,10),(0x1c5eac,9,11),(0x1c599d,9,12),(0xe2d0f,10,10),(0x1c5f3f,10,11),(0x1c5a3c,10,12),(0xe2897,11,11),(0x1c51e9,11,12),(0xe2a9c,12,12),(0x67b8c4eb,12,55),(0x1be5b49,13,29),(0x26bcaca,13,39),(0x8910a6,13,43),(0x8b9dc39,13,45),(0x1d892f99,13,51),(0x19075f1,13,54),(0x1b35ceee,13,55),(0x9fcc3ca,15,55),(0xca1c764,16,55),(0x17bd73a,18,57),(0xf401141,20,55),(0x8fe3663,20,57),(0x1014c6b8,23,55),(0x15243632,24,45),(0x13e15612,24,55),(0x2ec3a31c,24,56),(0x2e3d5c1e,25,36),(0x2d0fc3,25,43),(0x21247ce,27,55),(0x492e0a0,27,57),(0x2f5aef68,29,36),(0x8f32551,29,39),(0x129dcaa4,29,45),(0xf5cb03a,29,54),(0x3bdbd3,31,43),(0x18509f5a,31,57),(0xe4bbb90,33,55),(0x3cbe0584,35,36),(0x68f39ac,36,43),(0x7ed7d8a4,36,44),(0x7bd43c66,36,45),(0x276d0f91,36,52),(0x2b57a830,36,53),(0x2c292922,36,54),(0x72e609bc,36,55),(0xb647a9,37,43),(0x222323cc,39,53),(0x14ae6a,41,55),(0x1306419,43,44),(0x288da8c,43,50),(0x170b443,43,54),(0xd34d0db,44,47),(0x46595dab,44,50),(0x2d9c6d1d,45,45),(0x1bfa1cf6,45,47),(0x59106c0,45,50),(0x263c55df,45,52),(0x25eb2db,49,53),(0x182d80d4,49,56),(0x13dab624,49,57),(0x6609bef5,50,51),(0x19221158,50,52),(0x1cd5a133,50,54),(0x5ee986b,53,54),(0x40b402c2,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x17eaddb,![1,-2,-3,0,0,0,0,4,1,0,2,-3,-3]),(0x3d4d2,![11,-21,-26,0,-2,3,2,40,14,2,21,-35,-28]),(0x2bd75,![17,40,-29,0,-1,-1,30,7,-16,13,-3,0,6]),(0x512e1,![7,4,3,0,-6,-1,7,24,20,11,2,-40,-32]),(0x4415e,![40,14,-30,0,13,2,-11,23,-33,13,-26,-15,22]),(0x98a298,![1,-4,3,0,-1,1,1,1,-2,-1,-3,0,0]),(0x96753,![11,-40,28,0,-15,14,13,9,-17,-13,-29,-1,-4]),(0xd6d5e,![5,8,-17,0,16,-12,-23,29,27,13,13,-40,-23]),(0x292551,![28,11,-33,0,-4,8,21,13,-40,22,7,-9,11]),(0x3a6976,![4,-4,2,0,1,-1,-2,1,-2,-2,-4,-2,2]),(0x724e1,![36,-37,20,0,14,-8,-19,15,-17,-20,-40,-25,20])]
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
theorem conclusion : AffineWireTree.Solves t1292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1292

namespace W113Vega13.C08.N1294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2cfe3,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x46d1c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x289a2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x2f35f,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201360130012f06]⟩,⟨2,0x24063,0x1101001210001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,617,0x110111000112,[.raw 2 0x35d5fd7 17 0x19311e3001290a240a1f0c1b3c0d013802]⟩,⟨2,17780,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1294.length) := [(13480,0,0),(26432,0,1),(26642,0,2),(26616,0,3),(26424,0,4),(26551,0,5),(26824,0,6),(26507,0,7),(26364,0,8),(26548,0,9),(26566,0,10),(26489,0,11),(26471,0,12),(13357,1,1),(26483,1,2),(26477,1,3),(26820,1,4),(26562,1,5),(26306,1,6),(26626,1,7),(26714,1,8),(26582,1,9),(26586,1,10),(26601,1,11),(26624,1,12),(0x546e90,1,36),(0x6751c,1,44),(0x5f1f5,1,50),(0x63528,1,56),(13334,2,2),(26626,2,3),(26382,2,4),(26649,2,5),(26743,2,6),(26535,2,7),(26565,2,8),(26642,2,9),(26585,2,10),(26544,2,11),(26488,2,12),(13446,3,3),(26474,3,4),(26493,3,5),(27003,3,6),(26571,3,7),(26413,3,8),(26390,3,9),(26533,3,10),(26674,3,11),(26768,3,12),(0x301d6e,3,35),(0x590354,3,36),(19037,3,40),(0xa9f4e,3,45),(0xc800f,3,46),(90858,3,50),(13445,4,4),(26461,4,5),(26314,4,6),(26665,4,7),(26623,4,8),(26569,4,9),(26612,4,10),(26667,4,11),(26795,4,12),(13366,5,5),(26488,5,6),(26546,5,7),(26705,5,8),(26744,5,9),(26600,5,10),(26535,5,11),(26445,5,12),(13600,6,6),(26560,6,7),(26270,6,8),(26326,6,9),(26524,6,10),(26607,6,11),(26696,6,12),(13299,7,7),(26623,7,8),(26558,7,9),(26580,7,10),(26637,7,11),(26635,7,12),(13400,8,8),(26717,8,9),(26621,8,10),(26570,8,11),(26471,8,12),(13375,9,9),(26593,9,10),(26468,9,11),(26410,9,12),(0x291849,9,55),(13291,10,10),(26561,10,11),(26542,10,12),(13320,11,11),(26709,11,12),(13426,12,12),(0x66d83,12,44),(36287,13,44),(0x3bfdf,13,45),(11055,13,46),(0x7db5a,13,56),(0x746e1,14,56),(9122,24,29),(41787,24,36),(10196,24,39),(2387,24,43),(0x34d53,24,44),(0xa4775,24,45),(2025,24,46),(0x1e7cf,24,50),(0x3245a,24,55),(1858,25,29),(0x2c480,25,34),(0xbaba9,25,36),(0x1cfa5,25,39),(77604,25,46),(48658,25,53),(6393,25,55),(0xa0431,25,56),(4402,26,56),(65433,29,30),(26081,29,39),(86386,29,44),(0x9273a,29,45),(29895,29,48),(78662,29,54),(0x20ff2,29,55),(0xaafb1,31,44),(0x4bd9a,35,47),(0x31ab9b,35,54),(0x48bad,36,43),(0x198a53,36,44),(0x1df8b,36,47),(0x1b120e,36,52),(0x26f0b5,36,53),(0x147087,39,39),(66300,39,43),(0x6069a,39,52),(0x47e9f,39,53),(0x65002,39,55),(1928,43,43),(0x1af47,43,44),(7128,43,49),(0x2f399,43,50),(28721,43,52),(79500,43,54),(16410,43,55),(0x183760,44,47),(0x3e8b0a,44,50),(0x20fc09,44,54),(0x13cb2a,44,55),(0xa146f,45,45),(0x1bf6f,45,47),(0xda502,45,49),(0x311cb0,45,50),(0x30204,45,52),(0x19067b,45,54),(0xa6a2f,45,56),(0xbbeea,46,56),(0x2c9c08,47,56),(0xb7151,48,48),(0xa75d6,48,56),(0x112ff4,50,52),(0x132ba0,52,56),(0x1af09,53,55),(0xd3b79,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(617,![22,-16,20,-18,-36,25,-3,-11,7,26,3,-22,-40]),(1157,![17,-16,8,24,-18,-6,40,-3,-20,-13,-3,2,6]),(17062,![1,1,-1,1,2,1,2,2,1,-2,-1,-4,-2])]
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
theorem conclusion : AffineWireTree.Solves t1294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1294

namespace W113Vega13.C08.N1298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5131a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x1ef91,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x211ff,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,18827,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x137012f012e060130020304]⟩,⟨2,4289,0x110112001110,[.raw 2 0x35d7f57 8 0x138020304013302]⟩,⟨2,65449,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x25480,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020138020304]⟩,⟨2,33696,0x1001002111001,[.raw 2 0x1f7f57d 8 0x133020304013802]⟩,⟨2,12003,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,31603,0x110112000110,[.raw 2 0x35d7fd7 8 0x138020133020304]⟩,⟨2,33052,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,53262,0x100100211100,[.raw 2 0x37dfd5f 25 0x12e020f3b053905360a330a2d041f041e041d0419040e1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1298.length) := [(2418,0,0),(5337,0,1),(5291,0,2),(5384,0,3),(4975,0,4),(5447,0,5),(5464,0,6),(5426,0,7),(5436,0,8),(5258,0,9),(5314,0,10),(5240,0,11),(5297,0,12),(2611,1,1),(5274,1,2),(5229,1,3),(5186,1,4),(5234,1,5),(5323,1,6),(5303,1,7),(5407,1,8),(5283,1,9),(5287,1,10),(5143,1,11),(5056,1,12),(0x51ef9,1,59),(2649,2,2),(5210,2,3),(5132,2,4),(5212,2,5),(5295,2,6),(5315,2,7),(5503,2,8),(5307,2,9),(5237,2,10),(5081,2,11),(5100,2,12),(2597,3,3),(5389,3,4),(5224,3,5),(5234,3,6),(5190,3,7),(5235,3,8),(5228,3,9),(5212,3,10),(5210,3,11),(5209,3,12),(0xbcc07,3,13),(0x63c22,3,26),(0x32532,3,33),(10085,3,40),(0x199b55,3,44),(0x1634e1,3,45),(0x16fc55,3,52),(0x1beb6,3,53),(0x370f5,3,54),(2893,4,4),(5462,4,5),(5193,4,6),(5069,4,7),(4397,4,8),(5021,4,9),(5249,4,10),(5855,4,11),(5974,4,12),(2599,5,5),(5155,5,6),(5175,5,7),(5133,5,8),(5207,5,9),(5257,5,10),(5309,5,11),(5220,5,12),(2543,6,6),(5166,6,7),(5208,6,8),(5402,6,9),(5290,6,10),(5308,6,11),(5235,6,12),(2615,7,7),(5423,7,8),(5441,7,9),(5260,7,10),(5170,7,11),(5129,7,12),(3124,8,8),(5767,8,9),(5320,8,10),(4632,8,11),(4560,8,12),(2658,9,9),(5248,9,10),(4896,9,11),(4886,9,12),(0x1c6a7b,9,59),(2636,10,10),(5192,10,11),(5137,10,12),(2793,11,11),(5683,11,12),(2890,12,12),(38971,13,36),(17004,13,45),(0x1b712,13,46),(49537,13,49),(13397,13,57),(5820,13,59),(0x6aa84,15,57),(26778,16,57),(0x20081,17,57),(0x41411,18,57),(0x2671a,24,44),(0x1bb3b,24,45),(9378,24,46),(0x297c9,25,49),(45833,25,52),(0x31ad9,25,57),(0x832bf,25,59),(27239,29,36),(0x354c6,29,39),(0x27f99,29,55),(24412,29,58),(6455,29,59),(5729,32,43),(0x2267a,32,57),(60918,35,43),(97121,35,52),(0xd47fd,35,53),(0x220f17,35,54),(0xc90b2,35,55),(0x1bd89d,35,57),(0x68531,35,59),(0x49b86,36,43),(0x359fb1,36,44),(0xc9776,36,45),(0x879db,36,52),(0x41acb6,36,53),(13133,38,57),(1664,43,43),(5145,43,44),(30665,43,45),(37788,43,49),(0x27a31,43,50),(7672,43,54),(0x4e86b,44,47),(0x938a3,44,49),(0x120ae7,44,50),(0x49f5d,44,52),(0x31411,44,58),(24681,45,45),(0xfe332,45,47),(0x103183,45,49),(0xc0499,45,50),(51724,45,52),(0xadab4,45,57),(0x140c11,46,53),(0x225e7d,46,56),(21052,47,59),(0xe79b8,48,59),(0xd8b6c,50,57),(0xce8da,51,57),(0xed7d0,52,59),(0x12c85a,53,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17756,![1,1,0,0,-1,0,0,0,3,1,1,-2,-4]),(73,![11,13,-1,0,-15,2,-4,0,25,9,11,-22,-40]),(37249,![2,-1,3,0,-3,0,-1,-2,-3,4,-3,1,3]),(555,![1,6,12,0,-39,-6,0,9,40,22,1,-21,-20]),(2101,![4,39,-6,0,-2,-13,6,15,40,-19,4,-19,-40]),(445,![30,15,12,0,-31,-15,-38,-17,3,40,11,6,-8])]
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
theorem conclusion : AffineWireTree.Solves t1298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1298

namespace W113Vega13.C08.N1299
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1299.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,30730,0x1001100111200,[.raw 2 0x1f5f57f 32 0x193b323a1939323519333731192f192e012b161d021802160c1101871b013002]⟩,⟨2,51507,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x50256,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,71204,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,22827,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013302]⟩,⟨2,66580,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020138020304]⟩,⟨2,76861,0x110112001110,[.raw 2 0x35d7f57 8 0x138020304013302]⟩,⟨2,13146,0x1101001210001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,0x1a344,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,66438,0x1001002111001,[.raw 2 0x1f7f57d 8 0x133020304013802]⟩,⟨2,50411,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,18635,0x110112000110,[.raw 2 0x35d7fd7 8 0x138020133020304]⟩,⟨2,96051,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1299.length) := [(1384,0,0),(3925,0,1),(4120,0,2),(2921,0,3),(2428,0,4),(3142,0,5),(1896,0,6),(3686,0,7),(4360,0,8),(3078,0,9),(3572,0,10),(2380,0,11),(1744,0,12),(1453,1,1),(2475,1,2),(3022,1,3),(4071,1,4),(2991,1,5),(4429,1,6),(2403,1,7),(1711,1,8),(3275,1,9),(2509,1,10),(3369,1,11),(4323,1,12),(1435,2,2),(3214,2,3),(3728,2,4),(3102,2,5),(3454,2,6),(3112,2,7),(2812,2,8),(3074,2,9),(2574,2,10),(3282,2,11),(3080,2,12),(1680,3,3),(3201,3,4),(3192,3,5),(2769,3,6),(3517,3,7),(3622,3,8),(2831,3,9),(3419,3,10),(3403,3,11),(3061,3,12),(0x16d301,3,13),(5443,3,38),(50002,3,40),(0x1c6b19,3,44),(0x33d662,3,46),(0x69628,3,48),(0x1e203,3,52),(0x70f3b,3,53),(1610,4,4),(2814,4,5),(3880,4,6),(2538,4,7),(1974,4,8),(2772,4,9),(2866,4,10),(3704,4,11),(4466,4,12),(1688,5,5),(3076,5,6),(3358,5,7),(3590,5,8),(3600,5,9),(3416,5,10),(3070,5,11),(2820,5,12),(1593,6,6),(3484,6,7),(3528,6,8),(2260,6,9),(2586,6,10),(1896,6,11),(3990,6,12),(1652,7,7),(3170,7,8),(3818,7,9),(3106,7,10),(3750,7,11),(2736,7,12),(1628,8,8),(4712,8,9),(3634,8,10),(4116,8,11),(2096,8,12),(1841,9,9),(3690,9,10),(1790,9,11),(1852,9,12),(2137,10,10),(3838,10,11),(2616,10,12),(1736,11,11),(3164,11,12),(2816,12,12),(306,13,43),(0x2fddf,13,45),(0x1dbf5,13,49),(1452,13,50),(4588,13,51),(19553,13,54),(38211,16,53),(15518,18,43),(54612,20,53),(17476,23,53),(0x2f28a,24,45),(77863,24,53),(12208,25,43),(78815,25,50),(0x3992f,25,55),(53933,29,46),(41247,29,58),(0x718a5,31,53),(5957,32,43),(2313,32,53),(0xc2fa2,35,47),(0x2828b7,35,50),(0x208aa,35,52),(0x231aca,35,55),(0x44ace,35,57),(0x1f54b,36,43),(0x285eb5,36,44),(0x15ffdd,36,53),(0x35908f,36,59),(9450,38,50),(0x1b667,39,59),(1301,40,43),(705,43,43),(80947,43,45),(59415,43,49),(0x1890c,43,50),(6654,43,54),(31996,43,57),(18519,43,59),(0x3c797,44,47),(0x6e8fa,44,49),(0x20367,44,52),(0x7f828,44,54),(0x8bbc4,44,58),(0x100f96,45,45),(0xa98ac,45,50),(0xb1100,45,53),(0x12614b,45,57),(0x274c9,45,59),(0x36c72,46,47),(0x127a16,46,56),(0x120548,49,53),(0xf7816,50,50),(0x69466,50,51),(57569,50,54),(0xe537f,50,55),(0xc5d35,50,59),(0x2442a,52,53),(0x25005,52,57),(0xf27e3,53,57),(0x44937,55,57),(0x6a832,56,57),(0x6ee2d,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63,![15,-13,-7,0,-15,6,-33,4,28,19,34,2,-40]),(7874,![0,0,2,0,0,-2,-3,0,1,-4,0,4,1]),(0x1bf98,![2,1,1,0,-1,-1,1,-2,-4,2,-3,2,4]),(153,![31,-24,8,0,-32,9,17,9,7,40,-21,-11,-39]),(74,![12,15,23,-9,-13,-13,-27,-17,8,40,15,3,-38]),(553,![29,-28,-5,9,-22,4,40,-12,-30,35,-15,26,2]),(98,![8,-26,12,20,-5,-4,-20,17,10,-25,2,40,-16])]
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
theorem conclusion : AffineWireTree.Solves t1299 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1299

namespace W113Vega13.C08.N1300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x781789f2ddf5f901d37e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x265c87b5ff71a6fabc16,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x87a84251f36cd5abbc70,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x5db3014beb27e79d7e72,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13102013a012f012c020708]⟩,⟨2,0x2639c1385b8eb32bde72,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x17c64661a4366c93e4ba,0x100100121100,[.raw 2 0x37df75f 12 0x12e02013a0136012f020708]⟩,⟨2,0x6b1a77026f46b7a4c178,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020138020304]⟩,⟨2,0x1884486759db9e818b82,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0x339bdd1cf5a0818e005e,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x6e9e825e610d6141439a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x22b94f16a0c1287b500e,0x120101111000,[.raw 2 0x37dd57f 12 0x13a0135012c022408012f02]⟩,⟨2,0x21d6ca08809a18f73296,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x739cacb8b47346f9bde6,0x121001010011,[.raw 2 0x377ddf5 12 0x13a012f012c060135022404]⟩,⟨2,0x182deeff36df039fb760,0x120001010011,[.raw 2 0x37fddf5 25 0x13a021937643519321931012b012832240a1f141b14147d15]⟩,⟨2,0x20314fc8208242f5cc58,0x110001021011,[.raw 2 0x35fdf75 32 0x13a0203044b384b371935322f4b2e032b012a022932220a194618140e01c819]⟩,⟨2,0xacdb226d7290ec3ab3e6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,0x36c66e7bbb1b1dcd048,0x110112000110,[.raw 2 0x35d7fd7 8 0x138020133020304]⟩,⟨2,0x44eba5982bcf40e1fcb8,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013302]⟩,⟨2,0x1e79661a48b97e9a0c2a,0x110112001110,[.raw 2 0x35d7f57 8 0x138020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1300.length) := [(0x2f2fe0ba16eaa2ffd9024,3,13),(0x177c9eac588a57ab280e,3,38),(0x54cf5ad97cabc4129798,3,40),(0x7c82e8b7cff5437e9b6,3,43),(0x9cfda2c846fb32607f6e,13,58),(0x3e5141d293eba3ba3918,14,14),(0xf1641da49167b00f9bc,14,51),(0xc9743e08d89c9a552a0,14,58),(0x69ed3930798569cd67e,16,43),(0x6af98bf5c2bbce30cf9a,16,45),(0x879683def34dc4a96506,16,46),(0x261820e6408465f07b736,16,58),(0xfbf5d447c4863f4e4dee,17,46),(0x1a995e11d6bc2f3dd1416,17,50),(0xdfc3f681adc027987d42,18,50),(0x1eb0f5b3177393a8d8d26,18,58),(0x49f3d6d797890e4694,19,58),(0xaac8fa2adc66c24d2670,20,58),(0x7dd05aa7e99255d9315a,22,47),(0x35710ce043033d578f2,22,57),(0x97e100d7b437fead29d8,24,35),(0x679327242e324c29ea62,24,39),(0x14cf23e680b1c4b530f6,24,43),(0x940feb00dada92d6c4b4,24,45),(0x9dde5c36804bfd77bc66,24,46),(0x11091d7da5022952f6306,24,58),(0x210a9be4460ee0f0ef34,25,29),(0xf3f1e8c8129fd623c2e,25,43),(0x67852c469317e04d55ea,25,47),(0x106727dffc5a5ff77a26,25,53),(0x562ba0a8b8d4a69f60f6,25,55),(0x320681cd06de6eb1fe06,25,57),(0x31451fa47c38acae18b6,26,57),(0x8c5ce138fa78f15c4b4,29,29),(0x26a59429f5f642bcd7710,29,44),(0xdc3a4471b4ec00f8f3cc,29,58),(0x69f72da7e6da20e41ad4,31,31),(0x80e73d4a384813b5838,31,43),(0x19b07a00833a1f4dfad7a,31,46),(0x101bafabc785d951db70,33,46),(0x6e834af7b3c680739ec8,33,50),(0x111fa24db05c42fa75732,33,58),(0x20ae364bc1a4e681b33ac,35,47),(0x9748df12837f5e8746b8,35,49),(0x1c8e13281e533b79570ec,35,55),(0x40ee264905e63f2f332cc,35,57),(0xa0ab813476aef7a5a72,36,40),(0x150663c32322a10da11e,36,43),(0x2d8ff10ff119b26d91602,39,39),(0x1fce6f63696208d8fba5,39,40),(0x18d794c58428020d815f5,39,56),(0x64280e5f54ad4ec842,40,40),(0x1e98d1b3eeb9ae9e079,40,43),(0x1b874b055a4e124f7c4,40,44),(0x151c982bf8110f29923b,40,51),(0x19af8e812c80be527c6,40,54),(0xaba13da77c2eb3868fe,43,44),(0x37c86d9aa946c365a4a8,43,50),(0x145afeaddd5d142fb60,43,54),(0x523edfdfd1874a46e3f,43,56),(0x1049f980e41b443441a9,43,57),(0x325c915110d3d32df536,43,58),(0x19ee2882a66823e33192,44,54),(0x4841e7a40ead45d1a614c,44,55),(0x5a291c924f9e56ac59907,45,50),(0xad9c5146b0c29d82ab11,45,53),(0x11d48b2833d6be2729917,46,49),(0x10c71b87ea6d5df0f6e02,46,52),(0x38a40d4428d50c6ac79f,49,50),(0x888b7cde3a5636cc1a92,49,53),(0x26591c3a6d881dc2637df,51,51),(0x30424754bcdd5b4d7dfd6,53,57),(0x140637a493f42c2fb6f3d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1300

namespace W113Vega13.C08.N1304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,65609,0x121101010001,[.raw 2 0x375ddfd 34 0x193b03db394b3601e1354b3201c831022b07280a1f03a41d46183c1206d219012d02]⟩,⟨2,74278,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x1a7b4,0x1101002011011,[.raw 2 0x177fd75 10 0x13a0201390137012706]⟩,⟨2,98370,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x3162c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,28052,0x1000100121100,[.raw 2 0x1fdf75f 23 0x131020a3c0f3905380a350c1d021a0419021814031413]⟩,⟨2,12446,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2599f,0x1101001210001,[.raw 2 0x177ddfd 33 0x143c143a78390191337d32052c012b78230220061d22130611140e028e1b012702]⟩,⟨2,90697,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,29627,0x110101021100,[.raw 2 0x35ddf5f 32 0x13402323c193b0a350a32322f022b64220e1d041b041a2c190a180a0901b91b]⟩,⟨2,69163,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,52950,0x1020010101110,[.raw 2 0x1ff7757 34 0x12d02193b03db394b3601e1354b3201c831022b07280a1f03a41d46183c1206d219]⟩,⟨2,3379,0x110110201110,[.raw 2 0x35d7f57 25 0x53c0535052e05270a22021f021e021d021b02101415013302]⟩,⟨2,10663,0x110112001110,[.raw 2 0x35d7f57 8 0x138020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1304.length) := [(3036,0,0),(5969,0,1),(5365,0,2),(7198,0,3),(6701,0,4),(5783,0,5),(6166,0,6),(5587,0,7),(6545,0,8),(6235,0,9),(5874,0,10),(6383,0,11),(6165,0,12),(3165,1,1),(6824,1,2),(6357,1,3),(5190,1,4),(5906,1,5),(5747,1,6),(6322,1,7),(5792,1,8),(6072,1,9),(6601,1,10),(6140,1,11),(6196,1,12),(0xde565,1,57),(2490,2,2),(5638,2,3),(6294,2,4),(6779,2,5),(6525,2,6),(5515,2,7),(6642,2,8),(7337,2,9),(5476,2,10),(5539,2,11),(6705,2,12),(2544,3,3),(5477,3,4),(6317,3,5),(6752,3,6),(6935,3,7),(4641,3,8),(6564,3,9),(6097,3,10),(4852,3,11),(6807,3,12),(0xff2b1,3,29),(0xa6068,3,45),(0x188b87,3,53),(0x6c52f,3,58),(0x2f580b,3,60),(2791,4,4),(6214,4,5),(6193,4,6),(6910,4,7),(5186,4,8),(5886,4,9),(6443,4,10),(5790,4,11),(6152,4,12),(2991,5,5),(5427,5,6),(6052,5,7),(6415,5,8),(5298,5,9),(6214,5,10),(6327,5,11),(5564,5,12),(2974,6,6),(5765,6,7),(6259,6,8),(5727,6,9),(6246,6,10),(6709,6,11),(5647,6,12),(2409,7,7),(7276,7,8),(6969,7,9),(5818,7,10),(5931,7,11),(5980,7,12),(2502,8,8),(5589,8,9),(6385,8,10),(5774,8,11),(5800,8,12),(1853,9,9),(6293,9,10),(7128,9,11),(5365,9,12),(2777,10,10),(6197,10,11),(6064,10,12),(2673,11,11),(6425,11,12),(3135,12,12),(24825,15,43),(6625,16,43),(12834,18,43),(66613,25,29),(0x18a18,25,50),(0x1d5e2,25,59),(3613,28,43),(0x1e38f,29,36),(96073,29,39),(7443,29,43),(99510,29,44),(93651,29,54),(0x90f34,29,57),(51647,29,59),(23463,29,60),(0x2b6ba,34,45),(0x6dfa2,34,56),(0xe2f33,35,36),(0x9660e,35,47),(0x1511df,35,55),(76045,36,43),(0x305540,36,44),(0x193e31,36,53),(0x134582,36,56),(0x13cfc7,36,58),(0x70032,36,60),(0x4b4fa,39,52),(0x69e12,39,53),(0xafae8,39,55),(0x8399a,39,56),(0x2e3e7,39,60),(665,40,43),(74,41,43),(1787,43,44),(34777,43,50),(61555,43,54),(21425,43,59),(17775,43,60),(0x1206da,44,50),(0x62e01,44,54),(0x7502a,44,55),(0x1165bf,44,57),(0x8ed2e,45,45),(0x2a8b1,45,47),(0x21b902,45,50),(0x6aaeb,45,57),(0x913af,45,59),(0x373c8,46,55),(0x624f5,46,57),(0x30086,46,60),(70239,47,51),(0x578af,49,53),(0x43643,49,60),(0x3e618,50,56),(0x12d395,50,58),(0x13400e,51,58),(0x1a27c,51,60),(0xf7dc6,53,54),(0x87012,53,57),(0x50efd,54,60),(0x3efb8,56,59),(0x124a09,57,58),(0x2ae43,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(234,![37,8,-22,40,-20,-16,27,19,-30,26,1,1,5]),(255,![6,-35,23,14,-6,-3,-23,-23,6,40,29,-36,5]),(148,![3,20,-16,-40,-7,18,10,9,-9,12,4,-39,18]),(1450,![10,20,0,17,-2,-26,10,-14,-23,-6,-8,20,40]),(1920,![18,-6,-21,-18,-16,13,21,12,-24,40,-7,-11,10]),(101,![1,-40,15,27,1,-7,0,-7,-2,15,3,-3,5]),(1300,![1,15,9,8,-1,8,-25,1,-4,2,8,-40,20]),(2511,![21,-15,36,-17,-29,-8,-3,40,-38,-37,19,3,-8])]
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
theorem conclusion : AffineWireTree.Solves t1304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1304

namespace W113Vega13.C08.N1305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2038c,0x1101001210001,[.raw 2 0x177ddfd 23 0x53a143919331432052e14230613020e020d2d13012702]⟩,⟨2,0x2a09c,0x1101002011011,[.raw 2 0x177fd75 10 0x13a0201390137012706]⟩,⟨2,0x35aa7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,54425,0x110110201110,[.raw 2 0x35d7f57 10 0x1320130012706013302]⟩,⟨2,0x225b5,0x100100111200,[.raw 2 0x37df57f 21 0x12e02053c053605340a2f052d021f0419040e1411]⟩,⟨2,60849,0x121101010001,[.raw 2 0x375ddfd 24 0x4b3c19391932322e032b052803265a1d140e02ac13012d02]⟩,⟨2,18874,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,73735,0x110112001110,[.raw 2 0x35d7f57 8 0x138020304013302]⟩,⟨2,53950,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,35237,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,38223,0x1020010101110,[.raw 2 0x1ff7757 24 0x12d024b3c19391932322e032b052803265a1d140e02ac13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1305.length) := [(941,0,0),(3373,0,1),(2381,0,2),(1716,0,3),(1920,0,4),(1926,0,5),(2733,0,6),(3104,0,7),(2221,0,8),(887,0,9),(2841,0,10),(2589,0,11),(765,0,12),(977,1,1),(1540,1,2),(1449,1,3),(2061,1,4),(1901,1,5),(3016,1,6),(2803,1,7),(1624,1,8),(2590,1,9),(2466,1,10),(1890,1,11),(1862,1,12),(0x1d43e7,1,57),(564,2,2),(3076,2,3),(3197,2,4),(1821,2,5),(2230,2,6),(3443,2,7),(2467,2,8),(1993,2,9),(2868,2,10),(1768,2,11),(1346,2,12),(1199,3,3),(2506,3,4),(2845,3,5),(1003,3,6),(435,3,7),(2576,3,8),(2844,3,9),(1271,3,10),(1953,3,11),(3978,3,12),(0x34b53,3,29),(0xc6978,3,45),(0x35f579,3,53),(0x376fba,3,56),(0x4e928,3,57),(945,4,4),(2466,4,5),(1441,4,6),(876,4,7),(2113,4,8),(3359,4,9),(1141,4,10),(1553,4,11),(3733,4,12),(1323,5,5),(1785,5,6),(2430,5,7),(2271,5,8),(2829,5,9),(2049,5,10),(1535,5,11),(2969,5,12),(1760,6,6),(2799,6,7),(1966,6,8),(1160,6,9),(2988,6,10),(3480,6,11),(680,6,12),(909,7,7),(1172,7,8),(1456,7,9),(2287,7,10),(3167,7,11),(1977,7,12),(1214,8,8),(3427,8,9),(1540,8,10),(2226,8,11),(3243,8,12),(798,9,9),(1792,9,10),(2398,9,11),(2615,9,12),(1295,10,10),(3084,10,11),(1712,10,12),(1347,11,11),(1114,11,12),(1841,12,12),(23552,13,60),(10449,15,43),(15889,23,43),(45828,24,46),(1293,25,43),(0x405b8,25,45),(0x48603,25,60),(0x4dfdd,29,36),(0x55949,29,39),(4152,29,43),(0x221b5,29,49),(0x27c06,29,57),(0x1dddf,29,59),(0x446f2,29,60),(0x2335d9,34,56),(0xcc8c7,35,36),(6857,35,40),(99534,35,43),(0x5503d,35,53),(0x40afd,35,55),(72312,35,57),(0x2d04d,35,59),(0x9ccec,35,60),(0x208da,36,43),(0x95aa1,36,44),(0x1819e8,36,46),(0x32f89e,36,53),(0x17d3eb,36,56),(0x1bfe60,36,58),(0xdac73,39,46),(65639,39,53),(0xf4d6d,39,55),(19632,39,56),(1328,40,43),(12054,40,44),(25437,43,45),(19762,43,49),(0x21b67,43,50),(3881,43,51),(8539,43,54),(34440,43,58),(0x13fbd2,44,50),(0x11f974,44,55),(0x5c742,44,57),(0x4e7cf,45,45),(0x9fa20,45,47),(0x266934,45,50),(0xef989,45,53),(0x2b5c1,45,58),(0xbbafa,45,59),(0x731a2,46,53),(0x26f37,46,55),(0x2698f,46,56),(0x915a2,46,57),(0x2f9eb,46,60),(0xe40cf,47,60),(0x1fbb2b,50,58),(0xde17c,50,60),(0xc0527,51,58),(12075,52,59),(0xb9962,57,58),(0xb3022,57,60),(0x31fd5,58,59),(51220,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26,![16,16,31,-23,-19,4,-2,-40,-20,-2,-21,19,25]),(2569,![2,-8,-7,-40,-10,25,-2,11,3,29,-9,-37,7]),(719,![29,-3,-15,32,-16,-21,20,10,-29,40,-4,-4,21]),(1111,![24,12,2,-36,-27,-9,35,29,-21,-18,23,15,-40]),(1690,![18,40,-6,-9,-13,-5,16,-16,-25,-1,-15,14,27]),(18708,![1,-3,0,4,0,-1,2,1,-3,1,-1,2,1]),(46664,![2,-3,1,-4,-3,1,1,0,-1,4,0,-3,1]),(5,![20,-29,7,-38,-28,6,14,5,-11,40,0,-26,6]),(934,![14,-2,30,-7,-19,-6,-5,31,-31,-40,22,1,-10]),(246,![10,-2,-2,-17,-9,-30,35,-9,22,2,7,38,-40])]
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
theorem conclusion : AffineWireTree.Solves t1305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1305

namespace W113Vega13.C08.N1306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2f0ca355d70539b98579c0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x1d8e511ca7706117a7de930,0x121101010001,[.raw 2 0x375ddfd 28 0x64391936193519321931012b0128461d0a180a140a12019617012d02]⟩,⟨2,0xf0576ab62c34757a5b3830,0x120101010011,[.raw 2 0x37dddf5 25 0x193b193a1930192d012b012901c8243223321d019613013502]⟩,⟨2,0x1da0fe79356daae349e3480,0x1001100111200,[.raw 2 0x1f5f57f 10 0x136012f012e06013002]⟩,⟨2,0xe5f31ea8df757df5eae110,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x13ab95a79c7c0ef8a42d940,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020138020304]⟩,⟨2,0x21b2fdac58d2e17d11bee0,0x1101002011011,[.raw 2 0x177fd75 10 0x13a0201390137012706]⟩,⟨2,0xc1a26ee1cf9e763034750,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0x45e77c1df8ccf68e9d23a0,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13302010401390132012706]⟩,⟨2,0xef4394477c0ad6311e20b0,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013302]⟩,⟨2,0x135e152b505828c2db0bd30,0x110112001110,[.raw 2 0x35d7f57 8 0x138020304013302]⟩,⟨2,0x14b6763e937e842f76fed10,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x2a59aea018a60093538930,0x110110201100,[.raw 2 0x35d7f5f 12 0x13901320127060133020104]⟩,⟨2,0xba92decbacd2337c7f0860,0x100100111200,[.raw 2 0x37df57f 21 0x12e02053b053705360f2f041f02190215020e1411]⟩,⟨2,0xb1e46270b73aa13abd5600,0x10110201110,[.raw 2 0x3dd7f57 32 0x12702193b143a01873901873301a032012b018c230a192e130212140e02ac17]⟩,⟨2,0x7a882ff29c611f800c8240,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,0x87b082d9d16dc428d39800,0x110112000110,[.raw 2 0x35d7fd7 8 0x138020133020304]⟩,⟨2,0x1eb62ea963208cba869670,0x10112100100,[.raw 2 0x3dd77df 10 0x1390137012706013a02]⟩,⟨2,0xbe16301275cba3139c1440,0x1020010101110,[.raw 2 0x1ff7757 28 0x12d0264391936193519321931012b0128461d0a180a140a12019617]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1306.length) := [(0x18421aae120e92317ee46d0,3,40),(0x183370411abe7bcdde5250,3,41),(0x29265d0a158c9eee2965e,13,43),(0xef1bedae70bbfb9ad26bc0,13,49),(0x37fef3e9e21167dce4637f0,14,46),(0x4a8e7b12f0f16f43b2bec40,14,58),(0x1c58b856e066fbb851a750,15,43),(0x1a37b9ea4148954b52cc440,16,16),(0x1acb8e099fcfacae871c0,16,43),(0x955350e0680cde38da0f20,16,45),(0xbf95ea9f82cd206cc28af0,16,58),(0x422b780c8d95db6f4242ed0,16,59),(0x2ad5d618d396a3f5bcc3190,17,50),(0xb06d816a5ce60e1c52540,18,50),(0x2e82d39b4346e86610887d0,18,59),(0x9040c8240fafca73e50c80,19,46),(0x6549bf81c48eb1eb14a970,19,58),(0x3ca90d2a74ea36864714d40,20,53),(0x1a64c9698bf3c773d679b10,20,57),(0x4f38333722e0925cb59080,20,59),(0x65a086733195664938c310,22,47),(0xb8742caf3bb9e2e4201910,23,44),(0x914044ef620d40fcfbace0,24,24),(0x20ef4e8cb7924697acea0a0,24,29),(0x3bde4f64c09dbbb98ecc9e0,24,39),(0x289201114ccf743725d372,24,43),(0x323504f23429902ee366400,24,44),(0x10c36b21799bee2c97917d0,24,53),(0x611c36b6e0e15d29a2a73e0,24,59),(0xd808a4cae14d99b49e4e90,25,47),(0x30819ddd9dcb1ae890497d0,27,57),(0x8e80ff389eb9aa5db11f0,28,55),(0x220045d1b8ce387e15ee340,29,29),(0x90e7022f300c82f9c65f90,29,39),(0x2f4d50311247b81154ac150,29,44),(0x16383d9dfedfcdeca010410,29,56),(0x174913eb0145ed3725bba90,29,57),(0x47bfc1c4f6796e4214c9d20,29,59),(0x33998090f89b1f534532300,30,36),(0x216236f5cae110c5945160,30,43),(0x231d2846d1978c6bfc67e00,31,39),(0xe79a6597c58446e45893b0,31,46),(0x271980f04489f6ce81e9e0,31,56),(0x35498127ceb56966bb6eaf0,31,57),(0xa343be2a414708b9f295210,31,59),(0x83f243ea1c311b36bcb540,32,36),(0x4258bdcf4cedd531b15c0b0,32,50),(0xf156236f7806ec34e36a0,32,55),(0x208c6f5757313845e51f720,33,46),(0xc717bc033505dea80e04b0,33,50),(0x3fc9f489e3c87171cd07f0,38,55),(0x3eb58bc55a61b9a6b1e7a0,39,39),(0xa3f66cc066231d2261900,39,40),(0xab5a059dac21e6d6defda58,39,56),(0x3d1088363e59c04fef978,40,43),(0xa0961fc7c523011dd13b0,40,53),(0x23f639d59259068132cb60,40,59),(0x178a0a38003e5948cce2,41,43),(0x552eea0397e069ee2e7c68,41,49),(0x2e408fc69d1d1f51981198,42,51),(0xce84d402b38813f0e6d10,42,57),(0x11adaceb3cd28765d60ff8,42,59),(0x52493e9fa85e724d7e79b,43,43),(0xa4ba02ead80a386f296e9b,43,50),(0x240ad530e04617753b69f5,43,52),(0x70cdff248a8cf3fbfecdab,43,54),(0x3f2ca1e25744edf2593e0b,43,56),(0x4e91ac9a05e627628d5355,43,58),(0x8ee363116b616f946a8b390,44,55),(0x6b0e866c14e82f9176d9aa8,46,49),(0x84817e0027fddf46f5f620,49,50),(0x2638c86024b3e2be0538b70,49,59),(0x7837d9ae4527e01778a3998,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1306

namespace W113Vega13.C08.N1310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2769f0ed196fcb1eddb814,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13b02013002]⟩,⟨2,0x6888b6eb1aa3172dd2e3e,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13a020304013301320130020108]⟩,⟨2,0x3f8997091e888986640166,0x1102111000,[.raw 2 0x3f5f57f 8 0x13d020130020c04]⟩,⟨2,0x4236e4d8989eeb20f5356,0x2101111000,[.raw 2 0x3fdd57f 10 0x13d0201320130012f06]⟩,⟨2,0x2148882fbb8735e097dd6,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13d02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x1c0482b6b7c8a1cde8181a,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201330132013006]⟩,⟨2,0x3c1d31e7c8a97e83784e52,0x100100111200,[.raw 2 0x37df57f 27 0x12e02193d193705360534232f192d012b0c1f02190215160e4117]⟩,⟨2,0x58ea90a4e803536a3d646e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x1ab517686468ce25dcece4,0x100100121100,[.raw 2 0x37df75f 30 0x12e02413d413705360534412f412d032b1c1f0219021504143a0d019119]⟩,⟨2,0x132ef99b00119a65ebe50,0x1110012000111,[.raw 2 0x15f7fd5 8 0x130020c04013d02]⟩,⟨2,0x33ff46f9d2980be10ed2b2,0x1101001210001,[.raw 2 0x177ddfd 10 0x1330132013006012702]⟩,⟨2,0x918b5de4bf9fb922dcc7c,0x10210100110,[.raw 2 0x3df77d7 10 0x13a020104013c020c04]⟩,⟨2,0x1ad4c2df2157ba1bccc92a,0x110112001110,[.raw 2 0x35d7f57 8 0x138020304013302]⟩,⟨2,0x359a59fadff26c5f8d61ee,0x1110010020111,[.raw 2 0x15f7fd5 29 0x193819310f2f282e192d042b041d041a1410040f180e1a0d6419013d02]⟩,⟨2,0x88ac3ce548456baec8b0a,0x101201011011,[.raw 2 0x377dd75 10 0x13c020104013a020c04]⟩,⟨2,0x74f6f09570c55c351a31a,0x1101201011001,[.raw 2 0x177dd7d 10 0x13c020c04013a020104]⟩,⟨2,0x4e74db3c1fa2166aa68c,0x1101201011011,[.raw 2 0x177dd75 10 0x13c020c020106013a02]⟩,⟨2,0x2be06d05a90c26c071ec18,0x121101010001,[.raw 2 0x375ddfd 37 0x2ac3c193a02f739323702ac35323202ac31192f0a2b092a0c28092603ea1d09c91b012d02]⟩,⟨2,0x66b09b6e871eb1bff4668,0x1020010101110,[.raw 2 0x1ff7757 37 0x12d0202ac3c193a02f739323702ac35323202ac31192f0a2b092a0c28092603ea1d09c91b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1310.length) := [(0xe43659263503a36406830,1,41),(0x26afa647c1b38efff85b66,3,40),(0x39a9223217dfd8778c683c,13,16),(0xa337f1737f5a06adf1f4,13,29),(0x10b5afca25de6f253919c,13,31),(0x3080d1b007410ecf9dfdb0,13,36),(0x6a5e75f07a428f2a801ba,13,43),(0x861a887e93e2b423afb388,14,14),(0x3b8d62bacfc6f1d99ec8e6,14,57),(0xa78d80d7926e04273b24,15,43),(0x66ffe45f84f24f1f05a9c,16,16),(0x14d93802152fcec99b9f42,16,43),(0x1045c98e3eb1dc0b526fa90,16,45),(0x8eff28cab8aee0abe901cc,16,52),(0x11f580f3ccc28602529dd10,16,56),(0x429bd1946a457bb13252,17,43),(0x87ef8f3d968eb4bb8b1c1a,17,50),(0xa4d1aa2dd2271a0344f24,20,29),(0x133f695820eff3a73d9299e,20,45),(0x74129a23093c7e16a3264a,20,46),(0x1e88509ab5ce169f4b04da,20,58),(0x2625b576d66a64414b8d28,20,61),(0x2870614716fff63ed863a,21,50),(0x13fafa9963e1acbbb9924,23,46),(0xab1a889aaf41afff96c2cc,24,45),(0x19e4d06f0bd0f951430d4a,24,46),(0x692c55b50d6115cb0e39a,24,58),(0x3d7634af4c52dae646b0c,25,43),(0x5b942f14359175da4eb886,25,49),(0x3b5c17c15f3cde7b38cc76,25,50),(0x30282d8dced54b6ab87b86,25,51),(0x202843cea58aab056fe24,25,55),(0xbea520c4c9d5beb0fd054,26,29),(0x2a3e2a608b8626fd4f906,26,43),(0x1d30757c8e8329894ebf70,26,50),(0x25febb4fe9357e27c97e82,27,57),(0xdb407f60b7091e1b98a1c,29,29),(0x32cc3a4bc285c3a5c89282,29,39),(0x497f926be5c2754f52a416,29,58),(0x2feed2eff7f2571994ba6,30,49),(0x307cde50f1384b0d3addc,31,31),(0x6157472c94ed394646cae8,31,45),(0x18bb7a00a21059b3b5000a,32,49),(0x47846c85d1006e8a85074,32,59),(0xb269dee6c64356d2331598,32,60),(0xb2695faea2fe61b71ef20,33,43),(0x6885ce98906e9f259bdcb4,33,46),(0x5605260eed3fc412b4c3d0,33,50),(0xcfc42bcab6dfcc13c8d1a,35,42),(0x1b22f958a2775953bc886e,35,47),(0x154e07f5c66aa00776a51e,36,38),(0xb03b5527a0987ad4b257,38,43),(0xbcce68f8ea4b9e6b54493,38,50),(0x1011761bc2685cc39d14fa,38,61),(0xd08d86f947ec575aa78d,40,43),(0x7f035a74904531f9e857e,40,45),(0x63191c9597271d0237ac1,40,61),(0x36799c74942c615ae5ec,41,43),(0xaae92a9a60b8aa4f4e022,41,47),(0x3ef2c5952e28ec8f9135c,41,50),(0x138c27367888e600dc6d26,41,61),(0x2c5c37dcafadc278222b0,42,60),(0x891c24a78b6bf476d2e37,42,61),(0x11210e97b84409df8b9710,43,50),(0x9f690387f3a0f0af06045,43,54),(0x9b43ce6e509de905632c9,43,59),(0x1a561667900cbc6c133bc1,44,49),(0xfdf2cce94f0f9d9ebdfe92,46,49),(0x1491a3afddb8a7092b8d48,47,57),(0x1230fa73aceb8196e68c0d,51,51),(0x9ae1473b14fe3d552462bb,52,56),(0x707037fdc28037b88696b7,53,58),(0x4fd5db317a50d89c081723,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1310

namespace W113Vega13.C08.N1313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,25431,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x137012f012e06013c0130012d06]⟩,⟨2,2617,0x1001100111200,[.raw 2 0x1f5f57f 10 0x136012f012e06013002]⟩,⟨2,0x18e19,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x2b0ee,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201360130012f06]⟩,⟨2,69423,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,47239,0x1000210100110,[.raw 2 0x1ff77d7 30 0x13f02193e01e13c1939323501af344b2d012b0628641d32160a12039017]⟩,⟨2,92598,0x1000210101110,[.raw 2 0x1ff7757 41 0x13f013c012d0602ac3c193a02f739323702ac35323202ac31192f0a2b092a0c28092603ea1d09c91b]⟩,⟨2,55419,0x111201010001,[.raw 2 0x357ddfd 41 0x2ac3c193a02f739323702ac35323202ac31192f0a2b092a0c28092603ea1d09c91b013f013c012d06]⟩,⟨2,2168,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,0x1cdc8,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13d02013602]⟩,⟨2,38585,0x10210100100,[.raw 2 0x3df77df 12 0x13a02013d013c0136020108]⟩,⟨2,52895,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,28366,0x2101101010001,[.raw 2 0x375ddfd 10 0x13d013c013706012d02]⟩,⟨2,55273,0x1101201010011,[.raw 2 0x177ddf5 16 0x13d013c0137020108013c013a012d06]⟩,⟨2,7264,0x1101201011011,[.raw 2 0x177dd75 12 0x13d013c0136020108013a02]⟩,⟨2,11338,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,22994,0x1101001210011,[.raw 2 0x177ddf5 16 0x13d0133012c020108013c013a012d06]⟩,⟨2,30689,0x110101011200,[.raw 2 0x35ddd7f 12 0x13402013f013c012f022308]⟩,⟨2,61205,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x13302013c0138012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1313.length) := [(291,0,0),(1429,0,1),(3411,0,2),(3613,0,3),(3345,0,4),(4521,0,5),(2525,0,6),(3554,0,7),(5013,0,8),(3002,0,9),(2928,0,10),(2686,0,11),(3199,0,12),(1423,1,1),(3222,1,2),(3138,1,3),(4678,1,4),(3528,1,5),(2066,1,6),(2803,1,7),(5457,1,8),(2412,1,9),(2857,1,10),(2109,1,11),(2556,1,12),(76847,1,36),(0x1ea2a9,1,50),(64097,1,62),(0x58330,1,63),(1619,2,2),(3098,2,3),(3160,2,4),(3078,2,5),(3168,2,6),(3163,2,7),(2912,2,8),(3177,2,9),(3095,2,10),(3245,2,11),(3190,2,12),(1503,3,3),(3576,3,4),(3040,3,5),(2990,3,6),(3015,3,7),(3006,3,8),(3027,3,9),(2991,3,10),(3033,3,11),(3060,3,12),(7823,3,43),(0x18c0db,3,45),(0x1660dd,3,59),(532,4,4),(2654,4,5),(4510,4,6),(3479,4,7),(2522,4,8),(3971,4,9),(4285,4,10),(4355,4,11),(3706,4,12),(1406,5,5),(3698,5,6),(3214,5,7),(1735,5,8),(3531,5,9),(3155,5,10),(3621,5,11),(3477,5,12),(1142,6,6),(3097,6,7),(4024,6,8),(2567,6,9),(2627,6,10),(2269,6,11),(2694,6,12),(1625,7,7),(2820,7,8),(3006,7,9),(3018,7,10),(3054,7,11),(2955,7,12),(1063,8,8),(3393,8,9),(4003,8,10),(3837,8,11),(3073,8,12),(1503,9,9),(2548,9,10),(2682,9,11),(3279,9,12),(1532,10,10),(2558,10,11),(2419,10,12),(1239,11,11),(2857,11,12),(1863,12,12),(0xa3f6d,13,35),(2897,13,43),(0x41b4d,13,46),(21682,13,49),(35604,13,51),(0x5893a,13,60),(0x19879,13,63),(0x5a1ac,15,45),(18839,18,43),(0x19c95,24,63),(31734,25,29),(0xcfa4f,25,45),(0x1b56f,25,51),(0xadb9b,25,60),(0xbb147,25,63),(0xa7741,29,35),(1071,29,43),(0x1c940,29,48),(0x4eab0,29,57),(0x469f4,29,60),(56706,29,63),(0x981f0,32,60),(365,33,43),(36074,35,43),(0x10c6e4,35,53),(0x9a4c5,35,54),(0x26253d,35,55),(0x3a333,35,60),(51078,36,43),(0x67a53,36,46),(84281,36,47),(16831,38,60),(557,40,43),(1056,43,43),(66787,43,50),(20403,43,52),(4877,43,61),(0x1e4eb4,44,49),(0x59208,44,58),(0x1333ae,44,60),(0x73512,44,63),(0x127159,45,46),(0xe4772,45,49),(0xed21c,45,57),(0x4a045,45,59),(0x8c946,45,61),(5216,45,63),(0x3a549,46,50),(70947,46,52),(0xbf407,46,57),(89408,47,51),(0x31354,47,55),(80120,49,50),(0x5d63b,51,53),(0x640a3,51,59),(0x10b758,52,63),(0x3bfd7,54,60),(93652,55,60),(0x2012d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1464,![5,3,10,0,-2,-5,-19,-20,-7,15,-22,15,40]),(49116,![3,-4,-1,0,-3,1,2,4,-3,3,-2,-2,1]),(43493,![1,-2,-1,0,-2,1,0,-2,1,3,4,-4,-1]),(1789,![3,-20,13,0,-11,-3,0,15,-4,-20,22,19,-40]),(1668,![40,38,-3,0,-32,-23,27,0,-39,15,16,24,9]),(205,![11,-40,2,0,-6,19,1,10,-32,10,-18,2,15])]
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
theorem conclusion : AffineWireTree.Solves t1313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1313

namespace W113Vega13.C08.N1314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xcb006f74dfa8173c39e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x4c7204eb751398e5ebe,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201360130012f06]⟩,⟨2,0x2c33df6de78348df7cc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x12d8dd9a78fe66034da,0x1001100110210,[.raw 2 0x1f5f5f7 16 0x137012f012e020108013c0139012d06]⟩,⟨2,0x74957bfcb3d3b95be,0x1000100111210,[.raw 2 0x1fdf577 12 0x1310201040139012f012c06]⟩,⟨2,0xd0b655764d969879a2,0x121001011001,[.raw 2 0x377dd7d 32 0x13f023c3d3c3a193823373231372d012a3c24141d141916140a10140101aa1b]⟩,⟨2,0xb485118fd1f027414a,0x121001011011,[.raw 2 0x377dd75 12 0x13f020104013d013a013606]⟩,⟨2,0x2cef8212314a3fe1ee,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13c013a012d06013301320130020108]⟩,⟨2,0x1e5eac148492fe362a6,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201330132013006]⟩,⟨2,0x5b890703feaa3a14988,0x20110101100,[.raw 2 0x3fd775f 16 0x13c013a012d06013f013d0137020108]⟩,⟨2,0xa1924012db69ebe738,0x1000110120110,[.raw 2 0x1fd77d7 29 0x1e3d193a373814323c31052e012b041d1a190e18041064015a19013f02]⟩,⟨2,0x37def0d4d9528ba0fa8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,0x39854ef11de157f001e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13d02013602]⟩,⟨2,0x7e23199e36cf0ceeb4,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,0x20ad302a8b88f1c0b6,0x1001002111001,[.raw 2 0x1f7f57d 10 0x13c0133012d06013802]⟩,⟨2,0x2e10d71d235958b7b3a,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x13302013c0138012d06]⟩,⟨2,0x30001214a1a1838c42,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201320130012706]⟩,⟨2,0x1632d2f4b807c7a9000,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13302010401390132012706]⟩,⟨2,0x25888736e9421cf09d4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x1cb22500a141ec79d7e,0x1101001210001,[.raw 2 0x177ddfd 10 0x1330132013006012702]⟩,⟨2,0x2d7a421eb20ce0292c8,0x121101010001,[.raw 2 0x375ddfd 37 0x1c83f01c83c7d3a01af393237323201c8317d2f062b092a0828092602a21d079d1b012d02]⟩,⟨2,0x1728e7211565cd77584,0x2101101010001,[.raw 2 0x375ddfd 10 0x13d013c013706012d02]⟩,⟨2,0x10629c10bc8b9dc6a2,0x1101201011011,[.raw 2 0x177dd75 12 0x13d013c0136020108013a02]⟩,⟨2,0xdf95b69e8e1f1ac0c,0x1020110100100,[.raw 2 0x1fd77df 12 0x13d013a013606013f020104]⟩,⟨2,0x14c22e7707cece3cf98,0x110112000110,[.raw 2 0x35d7fd7 10 0x13802013c0133012d06]⟩,⟨2,0x72c0f03a1f813b5d9a,0x110112001110,[.raw 2 0x35d7f57 10 0x13c0138012d06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1314.length) := [(0x7e56e59821f0a1ff3a,1,38),(0x176934e8012e0cb82c6,1,41),(0x9fcef8f6a9816fa174,1,42),(0xc341a09d856760bea6,3,38),(0xc05d0317d0afea8c0c,3,43),(0x16c8049a7ad88f1fac,13,43),(0x1ee08abcb0cb7b318272,13,45),(0x810992f13752093a704,13,46),(0x61276199006d8ddf1a,13,60),(0x50206c76749a3036b54,13,63),(0xfa9382e36d508d452d2,16,46),(0x11c80b0185dd80ce7e7a,16,63),(0xff75d226a66bb6ca62,17,46),(0x41dd3b17a540dc96b16,20,55),(0x36ef6340456d1423d58,22,47),(0x35dcbd414eef7ab76a0,23,45),(0x19d03844a196857924c,24,29),(0x463659fa6220a0ea184,24,35),(0x9ee731e341315d0a9f4,24,45),(0xa91bd1cf9d8e90759e,25,46),(0x3a8929a622a4e906af6,25,49),(0x31170107e15bad41f1a,25,51),(0x1d56251543eee1c5d48,25,55),(0x99e051e9707373f8a4a,25,62),(0x94ed1b4c48b4dec68c,29,47),(0x55497fa17a60646a17c,29,52),(0x166124c81be145b48c4,29,56),(0xc79530d2efb93316dea,29,60),(0x673a8fbd0e6f7d6f98e,29,63),(0x549cb543731484f90f6,30,60),(0x27aa88a3d2886bef33e,31,63),(0x369cbe1ec89bda2ffdac,35,62),(0x32ea26d5db1f72b47cc,36,43),(0xa911c230f8c061ca53,38,46),(0xc8217f393190ed0ed1,38,60),(0x3a359027f969e4ec1737,39,39),(0x15e3747de33234b489f,39,44),(0x2d8959a36b46e358c7a,39,54),(0xf1ed8219b69b9d5cc9,40,45),(0x27064a65895985d5e4,41,46),(0x4155fe2621e97d56b8,43,43),(0x24d295988cbcdc58b2e,43,44),(0x2835a5a370baedf6927,43,45),(0x5a1dc70febb981abb60,43,50),(0x5502dc2894277312c29,43,54),(0x3a2f71d00abc68cbc7f,43,56),(0xe3a4cbbb99e5d0c769,43,57),(0x35a7cf5e26e75f5145,43,59),(0xba8c279dc121e201d2,43,63),(0x19d4b59b5847ac31a7be,44,49),(0x5548757199f395cf199c,44,54),(0x17d58701fe39bf880e38,44,55),(0x5f1f838fc415e5e01707,45,49),(0x739dde1f198be5783db,45,54),(0xacd385fe8ca77402b3b,46,46),(0x19ced7d28b8910ed1531,46,56),(0x1004b0bd06f449898ff2,47,51),(0x2f48492d59a0c4b92641,49,50),(0x2919b71ab7a5652c8a9,49,59),(0x2b86b384e84a42959d9,51,58),(0x4114e221859b458d77e,55,55),(0x624059ea3adb48cfb49,57,57),(0x1c4114001a143caf8850,58,58),(0xb383fe861a4e765d3c7,58,60),(0xac6daa06faa8b53dc1a,61,63),(0x2386b517841d0d40c0bb,62,63)]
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
theorem conclusion : AffineWireTree.Solves t1314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1314

namespace W113Vega13.C08.N1315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x9ab4af05c574a76cc7efd66,0x101201011011,[.raw 2 0x377dd75 10 0x13c020104013a020c04]⟩,⟨2,0x6736df0b029792c18d5cee6,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x137012f012e060130020304]⟩,⟨2,0x882acbd5583cfff4aff48b6,0x101101021001,[.raw 2 0x375df7d 33 0x13c0206b93e193d323a19321931192f09b02d1f2b0e2a2029141902b61809e219]⟩,⟨2,0x52c63d5d4ae20d87e96c034,0x2101101010001,[.raw 2 0x375ddfd 10 0x13d013c013706012d02]⟩,⟨2,0x4cf93184908be7ee635865e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1b09edf8fe5a5a0ac2824340,0x121101010001,[.raw 2 0x375ddfd 37 0x2ac3c193a02f739323702ac35323202ac31192f0a2b092a0c28092603ea1d09c91b012d02]⟩,⟨2,0x14524cadb945b0aa3999f41e,0x100100111200,[.raw 2 0x37df57f 21 0x12e02053e05390f36142f041f02190215020e1911]⟩,⟨2,0x1ff233e206014f9104d93bb8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x4a1a1ddc1ac2b295ca6c7de,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x13702013d020304]⟩,⟨2,0xca7487f3e5b49438dd9879c,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201320130012706]⟩,⟨2,0x4ca5a6348dbeb95b9109500,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13302010401390132012706]⟩,⟨2,0x9d779e45fb5f5766ee21aba,0x1001002111001,[.raw 2 0x1f7f57d 8 0x133020304013802]⟩,⟨2,0x807dfa20b1dcbb67743e2e4,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020138020304]⟩,⟨2,0xd0512bd5d1e727f8c233bca,0x110112000110,[.raw 2 0x35d7fd7 8 0x138020133020304]⟩,⟨2,0x96193db0d1705dc63306cf2,0x10110201110,[.raw 2 0x3dd7f57 27 0x12702053e053d053c0f39143314321423021904130212020e2817]⟩,⟨2,0x1b9678e0a91ac1850209d324,0x20110101100,[.raw 2 0x3fd775f 27 0x13a020304053e053d0a330532052d061d020e020d0a0c14031415]⟩,⟨2,0xa807f173e5bc2767c6983fc,0x1121001010011,[.raw 2 0x177ddf5 27 0x53e053d0a330532052d061d020e020d0a0c14031415013a020304]⟩,⟨2,0x31e6dba3864ae403c16344,0x1001000110201,[.raw 2 0x1f7f5fd 12 0x133012f012e060138020304]⟩,⟨2,0x18e98f57ad4d745c5bb4ffe,0x1001000111201,[.raw 2 0x1f7f57d 12 0x133012f012e020308013802]⟩,⟨2,0xdf6ce15743d8fcb5fb805c0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13d02013602]⟩,⟨2,0x172ce82c81389f723687550,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,0x6b191c50cd7bc31e8a94ce,0x110210000111,[.raw 2 0x35f7fd5 12 0x13d013c013a020108013602]⟩,⟨2,0x21e548a3aff71496f92341c,0x110110000112,[.raw 2 0x35d7fd7 14 0x13d013c013a0201080133020304]⟩,⟨2,0x401a94a3b661985b522afda,0x110110001112,[.raw 2 0x35d7f57 10 0x13d013c012706013302]⟩,⟨2,0xa1738908912023cbc2e06a,0x1010010020111,[.raw 2 0x1df7fd5 21 0xa380a31052f0a2d012b0214020e040d1411012c02]⟩,⟨2,0x12b442ab50fdfeb2f593170,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xcccfc823912e923bcfd8a1e,0x1110010000112,[.raw 2 0x15f7fd7 10 0x13d02013c0133012706]⟩,⟨2,0x25f41b39b25d59d28258d54,0x110001020111,[.raw 2 0x35fdfd5 27 0x2933e6430082b032a28210a2028160a131e120a0e039015013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1315.length) := [(0xdae2eed47824bcdd0e2f848,3,43),(0x27b9aa5b528ac53bb94d9c6,13,43),(0xe0b6eac2faecdc22253ba50,14,14),(0xea7aeff8eba0bd2b114c584,14,47),(0x1bca5f65811f7be9fd4d090,15,43),(0x7e7061b393f99c54bc7582,15,46),(0x11ed295942598866f54ae582,15,62),(0x6f78b6ca4ebfa301456f7d48,16,45),(0x3cbb1b0eb4aba7992db5b7c0,16,46),(0x13f60923ca901a815d1669a,16,62),(0xdb4ee52c11ec33bb91b940,17,43),(0x2ae13e5dc1d169e0cd7800de,17,50),(0x161c2969e9a2910a44e58ff4,19,62),(0x170bd8a8d460fa870cbbeee8,20,25),(0x24444c561e7d75d484fc9b06,20,53),(0x379ffa8f76835b9c8045a438,21,60),(0xf21220391bf6c8bde01cb10,22,25),(0x244e879c74c06f6fed270248,22,47),(0x20728b23641f0e27d50f5d8c,23,44),(0x2f1f85de1e38208a380f67c,24,24),(0x1df77341fdfb8da38e15f08,24,25),(0x38f34047526d668433fa6b8,24,32),(0x39c252dfabfdaff14d2231a4,24,55),(0x536311ba778c4e4d8bd79832,24,62),(0xcf7429539bda0f31e921884,25,25),(0x2720d0100c9d128e6b54dac,25,28),(0x1b25f6605aa2b87b8db568e,25,43),(0x386c73f53778048cd3b758d2,25,51),(0x26d556cfb5f002d0a9d3f0,27,29),(0x43948d3c5e53e448263b73a,27,58),(0xfc3232e57f969420b502b58,27,62),(0xb37e3146ff7d8d086776ba0,28,60),(0xf0818a128e9d8a5e377b484,29,29),(0x393afc0b0184a8331810d98,29,55),(0x47cb2fb5ba91b9dc2469363e,30,58),(0x22aa8beda7e46ff3a3f3adfc,31,62),(0x2867d06b0a9d84c1e2a5cf2a,32,59),(0x1f91630ce1080048a43f19c4,33,46),(0x986161175ef0562a0afd72c,33,50),(0x24dbe023e2485fd32200e63a,33,60),(0x44a0524035b5ded6740f369c,33,62),(0x1197cc89f7e5b53b8d830c,38,43),(0x613056755ddf2aade9fa8a,38,59),(0x4eca2244e5b49b926c84580,38,60),(0x46934e7483f49f284b71c3,40,43),(0x78079a8dd4c1bd2e6553720,40,45),(0x256931fd57db3499f988cd,40,47),(0x47e843fc2b356aba1be2ac0,41,49),(0x9fdf8e2f8a1104d777bae1,41,55),(0x115174ae7796e3d5e57bde4,41,58),(0xb09cebd302fef5b7c428520,41,60),(0x38a426f25c5fc98b0cad4d6,41,62),(0x4509eede5509883c4c0ae11,42,51),(0x926171e59ac5fd3d1aead7,42,60),(0x7b79f437bcc6a3059d75356,42,62),(0x6503982973630469d87bd,43,43),(0x12470fdb467effd6212e3cd,43,45),(0x65f7ddfe9e8697e08e5e7ed,43,49),(0xc7042021d2c598a55d4f87b,43,50),(0x39fffd824763f4291eccbaf,43,57),(0x1604c86d06c1227681c137c,43,59),(0x6e6beada6e15c9cb5a737d65,49,50),(0x72fe03b72d0c50eca85eb235,58,58),(0x4b558ccd03ef6939d296876a,61,61)]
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
theorem conclusion : AffineWireTree.Solves t1315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1315

namespace W113Vega13.C08.N1317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9ae4fb3519df1b40,0x1101001211001,[.raw 2 0x177dd7d 14 0x13301320130020308013a020104]⟩,⟨2,0x29bd94a668c5beb80,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13a02013301320130020302010a]⟩,⟨2,0x6b4cbbcb5dc8d640,0x10110200110,[.raw 2 0x3dd7fd7 14 0x13a020104013301320130020308]⟩,⟨2,0x9df0472e897fc4080,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x3fe6fa14534102c,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020138020304]⟩,⟨2,0x17fa5b8e23ec89e14,0x1001002111001,[.raw 2 0x1f7f57d 8 0x133020304013802]⟩,⟨2,0x78fbd7ff1dabd268,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201320130012706]⟩,⟨2,0x167ac111f28352a58,0x1001001211001,[.raw 2 0x1f7dd7d 10 0x1330203040138022204]⟩,⟨2,0x1d727cfdd5ac35c40,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013002]⟩,⟨2,0x1c551b30c91ff3fc0,0x100100111200,[.raw 2 0x37df57f 27 0x12e02053d053905380a360a33142f0a2d041f021d0219020e1917]⟩,⟨2,0x7bc2a707daf9201c,0x110110200110,[.raw 2 0x35d7fd7 10 0x1380222040133020304]⟩,⟨2,0x13c3ac4b94c1a3eee,0x110112000110,[.raw 2 0x35d7fd7 8 0x138020133020304]⟩,⟨2,0x299910f5d1bf8184,0x110110201110,[.raw 2 0x35d7f57 10 0x1320130012706013302]⟩,⟨2,0x5d01c0d448512cf2,0x110112001110,[.raw 2 0x35d7f57 8 0x138020304013302]⟩,⟨2,0x1b3810980da336200,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x34429bc75fc81d2b0,0x121101010001,[.raw 2 0x375ddfd 37 0x1963d323a01e13919370196351932019631322f052b032a0c2802a21d1e1205d51b012d02]⟩,⟨2,0x2752e14d2ebf2590,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013c02]⟩,⟨2,0x7ec59286963b7380,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,0x7f96ba327c098fc0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x967274e0dcad2480,0x1020010100110,[.raw 2 0x1ff77d7 31 0x13c02193d323919364b3519321931022b0228141f461d0a1201c80301af19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1317.length) := [(0x5248ec0cb5161f180,1,22),(0x1f8d2a3f0628c23000,1,46),(0xbebfb085934d6140,1,49),(0x16c7ab13dec230a22,3,38),(0xf3b233c11947bed2,3,40),(0xaa3ed2e00032a1b2,3,43),(0x23b2de8d02e716d772,3,58),(0x36ea1408e161fe80,13,43),(0x435b51bf3b1f00f00,13,46),(0x50ebc7f999e315c40,13,49),(0x3f40c28a3d154b0cc,16,60),(0x49eb3e429a24a7868,20,45),(0x3039ce9c2e1e08cc0,20,61),(0x1939ca8fdd1f1700,22,25),(0x731a616e5a13c6780,22,35),(0x1418c6eccee1a84e0,22,51),(0x4028285e7ebdf200,25,35),(0x45569db2d3b05ad00,25,50),(0x21f76dd187578a160,25,51),(0x262656811d75e040,25,53),(0x14a08f796e1e12620,26,51),(0x1ac3e5111d22a6700,29,29),(0xb557fd41c5b83c300,29,36),(0x71ca7aa874fa33bc0,29,39),(0x8740330b8cd81e0,29,43),(0x12aba6aef01410f00,29,56),(0xd3164ca81db4179c0,29,58),(0x42e9bcaac8d6a0180,29,59),(0x42e9bcaac8d6a0180,29,61),(0xd61e3de6bbf328780,35,47),(0x25c6dbc249ddc6f0a0,35,49),(0x735b6cca37410c020,36,43),(0x3a7dbe705b6bd14fe0,36,44),(0xa560071b83a5427704,36,45),(0xcb74129eee5fd0860,36,46),(0x1f14c2d7ee2bbb2046,36,60),(0x3da1805046b160cdc0,36,61),(0xa7c59850b6174d160,39,61),(0xe4284c04469e320,43,43),(0x445fab6cfe3a8da0,43,44),(0x10e9dda71f0b36be7,43,45),(0x276ff5e432c49b830,43,50),(0x5968b30f6e6cf960,43,52),(0x23f4939111ee93de0,43,54),(0x51a9759fe9973f70,43,56),(0x109bd00eebb3c1730,43,59),(0x23a6be3d52db91390,44,49),(0xd0b5b43df1cf232f0,44,50),(0x286386a3baab4c9827,44,54),(0xe03a567842d2a9679,44,55),(0x7eb53048b7dc9c540,44,59),(0x10925192333fd13875,45,45),(0xea245c3c52df42480,45,49),(0xfe428ee8cd1f0e5fb,45,50),(0x208859a2d97c7116ff,45,59),(0xa275944eb52ea5a30,46,50),(0x8d64ec70994add300,46,61),(0x57f87b19d1fd001e0,47,47),(0x13e8713caea2e998a0,47,51),(0x801665680efa854e0,49,50),(0xe54cd3dd7b3a5b920,49,61),(0xcf436566377658480,50,50),(0x1273be080097358660,50,52),(0xc71ebe8e6bd18cd96,50,60),(0x4d96c7f7dc06c86a0,50,61),(0x7d985d3ca6270f6e0,51,51),(0x61cf769f819a00330,54,55),(0x67958cf4419e19d8f,54,60),(0x3379e8cb6e43e7a0,56,58),(0x20fb7bfa44a423b060,58,58),(0x108554d008a7ae7940,58,61),(0x1284fed806c62434c1,59,60)]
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
theorem conclusion : AffineWireTree.Solves t1317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1317

namespace W113Vega13.C08.N1318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x103618b2,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x74a8001,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x137012f012e060130020304]⟩,⟨2,0x7f1196a,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201360130012f06]⟩,⟨2,0x1ce9c2f,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13a020304013301320130020108]⟩,⟨2,0x20d4469,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201330132013006]⟩,⟨2,0x2d157e9,0x1101001210011,[.raw 2 0x177ddf5 14 0x13301320130020108013a020304]⟩,⟨2,0x7a0f31,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x2867fcd,0x100100211100,[.raw 2 0x37dfd5f 23 0x12e020a3d05360535052c021f021d02190215020e0f13]⟩,⟨2,0x1dce8e6,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020138020304]⟩,⟨2,0x187f535,0x1001002111001,[.raw 2 0x1f7f57d 8 0x133020304013802]⟩,⟨2,0x94269a6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013602]⟩,⟨2,0x28de086,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1e35bbe,0x121101011001,[.raw 2 0x375dd7d 34 0x196397d3601af3519347d32062b01283c1f01961d0a18141203900302f719013c02]⟩,⟨2,0xc1ad85,0x110110200110,[.raw 2 0x35d7fd7 10 0x1380222040133020304]⟩,⟨2,0xa11eda,0x110110201110,[.raw 2 0x35d7f57 10 0x1320130012706013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1318.length) := [(34428,0,0),(70503,0,1),(70567,0,2),(70015,0,3),(69136,0,4),(70138,0,5),(70017,0,6),(69902,0,7),(69977,0,8),(70095,0,9),(69512,0,10),(70750,0,11),(70173,0,12),(0xe394f3f,1,1),(69990,1,2),(69805,1,3),(69517,1,4),(69851,1,5),(69146,1,6),(70157,1,7),(68468,1,8),(70190,1,9),(70069,1,10),(69021,1,11),(71330,1,12),(0x34f85a4,1,43),(0x31820703,1,54),(0x44dcb04e,1,61),(34557,2,2),(69795,2,3),(69748,2,4),(69854,2,5),(69328,2,6),(70285,2,7),(68902,2,8),(70557,2,9),(70791,2,10),(68193,2,11),(70811,2,12),(34910,3,3),(70011,3,4),(69796,3,5),(69780,3,6),(69774,3,7),(69825,3,8),(69790,3,9),(69838,3,10),(69811,3,11),(69795,3,12),(0x2bec52bf,3,15),(0x7b360dd,3,19),(0xe4480c3,3,23),(0x48f239ae,3,30),(0x137ecb3b,3,33),(34813,4,4),(69985,4,5),(70103,4,6),(70329,4,7),(70791,4,8),(69429,4,9),(70304,4,10),(69380,4,11),(69260,4,12),(35175,5,5),(69889,5,6),(69861,5,7),(69707,5,8),(70192,5,9),(69434,5,10),(69868,5,11),(69235,5,12),(35157,6,6),(68457,6,7),(68992,6,8),(71370,6,9),(68933,6,10),(71677,6,11),(71024,6,12),(34495,7,7),(69483,7,8),(70216,7,9),(69572,7,10),(70346,7,11),(70840,7,12),(35267,8,8),(70086,8,9),(70721,8,10),(68689,8,11),(69736,8,12),(34648,9,9),(68815,9,10),(71079,9,11),(67797,9,12),(0x513d3f0e,9,61),(34913,10,10),(70232,10,11),(69377,10,12),(34587,11,11),(70231,11,12),(34609,12,12),(0xb99d36,13,43),(0x12410025,13,49),(0x2c1d41c,14,29),(0x56b9c72,20,45),(0x1db2954e,20,60),(0x296f20e,24,29),(0x1092bc1,24,46),(0x379214a,25,29),(0x20619d,25,43),(0x19b367f,25,58),(0x163f8fe1,25,61),(0x11fbde0,29,29),(0x12dd8d23,29,31),(0x1d7cbe28,29,44),(0x1af9aa02,29,50),(0x848ab9e,29,54),(0xff31f29,29,55),(0x12934b67,29,56),(0xf8f1c6c4,35,36),(0x12847c9,35,49),(0x100c36ff,35,50),(0xfff4139,35,54),(0xb5e16a,36,43),(0x1e0451e7,36,45),(37386,43,43),(0x579a332,43,44),(0x5e4a7,43,46),(0x7999e7c,43,49),(0x8e1901c,43,50),(0x4cc19df,43,61),(0x372931bf,44,47),(0x7c7efe22,44,49),(0x9aa17348,44,50),(0x31458813,44,54),(0x49a81e45,44,55),(0x4fcf30b,44,59),(0xca593aa,45,49),(0x9d562ebd,45,50),(0x5496cdc,45,54),(0x23072c8b,45,55),(0x22ff4665,46,47),(0x117a4c99,46,49),(0xa11bc63,46,52),(0x20064fc,46,54),(0xa428dcc4,46,56),(0x6e7d9f2,47,51),(0x46e74cd,47,58),(0x18833473,47,61),(0x21f86b10,48,61),(0xc0a9ec5,49,53),(0xe8712ee,50,60),(0x4b09ff75,52,61),(0x21af257,53,55),(0x3296f683,54,60),(0x812ed61,56,58),(0x1fd65985,56,61),(0x4727f7f,58,60),(0x4132e8c,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x51128,![8,0,4,0,-7,7,-31,-39,-24,35,-4,35,40]),(12067,![7,-8,8,0,-33,-32,10,-1,4,1,40,18,-6]),(0x97f88,![5,40,23,0,-13,-3,-22,16,-14,-19,7,-17,16]),(0x123d9a,![14,-1,-2,0,-15,25,2,19,-3,17,8,-21,-40]),(0xc57c7,![4,0,-1,0,-4,-11,23,21,6,-40,-6,11,-17]),(0x539a3,![21,8,-3,0,-26,9,26,34,-5,-13,14,-23,-40]),(0x162221,![11,19,1,0,-29,9,36,-2,-40,28,-22,36,19]),(0x47dd8,![13,-22,-38,0,2,6,-4,2,-20,40,24,-40,25])]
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
theorem conclusion : AffineWireTree.Solves t1318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1318

namespace W113Vega13.C08.N1319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2f15b4e1e8c4f44e2492,0x1001100111200,[.raw 2 0x1f5f57f 19 0xa3b053605320531021d061802160f0f013002]⟩,⟨2,0x2ebdffc67a05d1af19f6,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x137012f012e060130020304]⟩,⟨2,0x136e545111ebfc69872,0x10110200100,[.raw 2 0x3dd7fdf 25 0x13a020a3b0532052d052c021a021902130212020d14030f15]⟩,⟨2,0x6e5d9fee80e0f2fe558e,0x20110101100,[.raw 2 0x3fd775f 21 0x13a0203040a3b053605320531021d0216060d0f0f]⟩,⟨2,0x70df053085e56db1fc8e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x6f66cc0f3aaf54c179fc,0x110112000110,[.raw 2 0x35d7fd7 8 0x138020133020304]⟩,⟨2,0x1fafac2b113ca10179b8,0x110112001110,[.raw 2 0x35d7f57 8 0x138020304013302]⟩,⟨2,0x18a3bfb8ae0e62dd70f4,0x110110201100,[.raw 2 0x35d7f5f 23 0x13901320127060a3b053605320531021d061902160f0f]⟩,⟨2,0xfb24ee0307afa65c3f4,0x110111001210,[.raw 2 0x35d5f77 12 0x1380203040133012f012e06]⟩,⟨2,0x31c3b1f9ebaba2a28b4c,0x10110200110,[.raw 2 0x3dd7fd7 29 0x13a0201040f3b0f390f3319321423021a041908120211040d46033217]⟩,⟨2,0x4cc42fcfead755718f18,0x120101010011,[.raw 2 0x37dddf5 25 0x143b053605320f2d0a2c012b4624041e101d080d3c15013502]⟩,⟨2,0x16eb155440f6e15968d2,0x1001112110000,[.raw 2 0x1f575ff 10 0x137020704013b020304]⟩,⟨2,0x28e324251c0d2811fe9e,0x1121001010011,[.raw 2 0x177ddf5 21 0xa3b053605320531021d0216060d0f0f013a020304]⟩,⟨2,0xa2e3340648aee1ea184,0x1121001011011,[.raw 2 0x177dd75 29 0x693b50365032192f192d012b0c210a1d0c16360d02840301a017013a02]⟩,⟨2,0x388b591f790ab985c324,0x100100111200,[.raw 2 0x37df57f 27 0x12e020a3b05390538193605350a34282f061f08190215040e3217]⟩,⟨2,0x38017e252b3d2d3850a0,0x1101001210011,[.raw 2 0x177ddf5 29 0x193b0f32052d052c1423041a06190a1302120211060d3217013a020304]⟩,⟨2,0x199d3664af6c97d4ac6,0x1101001211011,[.raw 2 0x177dd75 25 0xa3b0532052d052c021a021902130212020d14030f15013a02]⟩,⟨2,0x4d41e43c2a66c176d2dc,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4229e6aaaddf494b8b0,0x121101010001,[.raw 2 0x375ddfd 30 0x193a4b391936193519341932192f012b0128461d0a18141201af19012d02]⟩,⟨2,0x20b443f8970ba5a0a42,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x4428cee5684764fca154,0x110011000211,[.raw 2 0x35f5ff5 19 0x130020a3b053605320531021d061802160f0f]⟩,⟨2,0x95a99ebe999003efc26,0x110011001211,[.raw 2 0x35f5f75 12 0x1300203040137012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1319.length) := [(0x27e0999d2e0c999855c2,3,40),(0x2f75f0f70d2d56d890aa,3,41),(0x4226b3ceefde1ee85954,13,14),(0x51daaf29676663ee26a,13,43),(0xf651931b99395218d67c,13,49),(0x34413ce1a60a997e1eda,13,50),(0xec5cc83eb78a7dfb4784,14,47),(0xbc5053a9187fe6ab0300,16,45),(0x52cd209405f50188cb8,16,46),(0x18b56a1fdf9ec7f964b8,17,29),(0x1537f966251dcfe85c934,17,50),(0xa2e298a055395b10b3c,18,43),(0x1f8437938d8deda509606,19,59),(0x198a7a4befd6dd221470,20,20),(0x69b82510991c02593bc0,20,53),(0x9ee2418b1e05e15a3f4,21,50),(0x71313842a24e354962c,22,24),(0xe6d97eb5aecb2e06d04,22,47),(0xf2c1aa3b97cedce677be,23,44),(0x3a734fb9bad1333c304a,23,53),(0x51e6eac640541617d498,23,58),(0x4c70f1e0b253d4c2e24,24,32),(0x16f08ac2bd9f9b48772,24,43),(0x17f0f615c55da07326f52,24,45),(0x999d6a33924b30eadffc,24,46),(0x66525a2eea9c0e2ad024,24,58),(0xe3c41fe2d78e7687fc12,24,59),(0x4d4afa0adc2076fa4708,25,25),(0x8442ee0e904c33be1a12,25,50),(0x5b4177d8b4653a2ded94,28,55),(0x9aec8236b7deccf3928,29,32),(0xb51153f2ab76ccca822,29,38),(0x8168975469b628d660,29,43),(0x9d6ae65612f67c013446,29,49),(0x7ff04ffd6b6a2ff2a07c,29,52),(0x77f82d1aec6edaa6adb8,29,54),(0x1627d02277162a07677c,29,55),(0x124f2d4a9bc28811247e,31,43),(0x1ce9ae6d25a9ef44f056c,31,44),(0x1bb5eff5d021931c3a428,31,45),(0x5d05aba1d1febf410808,31,52),(0x11a9d653d47203d6bf594,31,57),(0x38ea373187cee4920dbc0,31,59),(0x521b28dc7e03bb6c7a6e,32,50),(0x3212ddc49460af4a110,33,43),(0x24f195a9be2f03d91bba,33,46),(0x10423a9d27e3c6e026d0e,33,50),(0x2c9e82e3e0ca4f6b68c8,36,38),(0x453b937f1739ceb9db,38,43),(0x13271ca83cf861225d9f,38,49),(0xe2b6841202cda28a8d9,38,50),(0x9bf8fe2c540e1f46fb9,38,56),(0x14dca728482fa2b07cd68,39,58),(0x989625d44f0d2b53f4,40,43),(0x4e0ac8465030ab855d7,40,59),(0x18ecd43c7d73dd02f6c,41,43),(0xe216fed98b4bd8c21bf,41,59),(0x292429ef6d0eaa9574c3,42,44),(0x15899ba53acaee3197a9,42,59),(0x9913655774ed490435,43,43),(0x16817f81e2e0fd665ebd,43,49),(0x2a213456ede8739b85fa,43,50),(0x11019f12c6d4217dc19f,43,56),(0x597f59088f62dc3a41ad,44,55),(0xa774e20ba46a1087c33b,46,46),(0x264469b56d1f1da44dd32,46,49),(0x912cb8af3c86f5dc4ac2,46,56),(0x164f3335407380c3c26d,52,52),(0x32a2bb614b7a3e07f6bb,52,56),(0x219debbb9faff54808d97,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1319

namespace W113Vega13.C08.N1321
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1321.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x32dcd92,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,0x5cfaff,0x210010000111,[.raw 2 0x3df7fd5 8 0x135020132020604]⟩,⟨2,0xc227147,0x110010000112,[.raw 2 0x35f7fd7 21 0x135020a330531021f021d0217021402120a030f11]⟩,⟨2,0x110aa45,0x110010001112,[.raw 2 0x35f7f57 27 0x13502030405342333143105251424061d061b0417021402122d15]⟩,⟨2,0x14bcb2a9,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x11f3951,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x25aa992,0x111011000211,[.raw 2 0x3575ff5 10 0x130012f012c06013102]⟩,⟨2,0x2cace29,0x1001101111002,[.raw 2 0x1f5d57f 21 0xa330531021f021d0217021402120a030f11013502]⟩,⟨2,0x208c0c1,0x1201101111000,[.raw 2 0x1f5d57f 8 0x132020604013502]⟩,⟨2,0x79848f,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x3606b7,0x1001101110002,[.raw 2 0x1f5d5ff 27 0x5342333143105251424061d061b0417021402122d150135020304]⟩,⟨2,0x727aedb,0x1101001210001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,0x5fb874c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1321.length) := [(0x7d872,0,0),(0xfad33,0,1),(0xfade5,0,2),(0xfaffb,0,3),(0xfade4,0,4),(0xfb1f5,0,5),(0xfb2d4,0,6),(0xfb171,0,7),(0xfacc7,0,8),(0xfb3a3,0,9),(0xfafbb,0,10),(0xfb34e,0,11),(0xfb09d,0,12),(0x7d72f,1,1),(0xfb077,1,2),(0xfb048,1,3),(0xfb435,1,4),(0xfb213,1,5),(0xfb01d,1,6),(0xfaddb,1,7),(0xfb7a4,1,8),(0xfafa2,1,9),(0xfaaa8,1,10),(0xfad85,1,11),(0xfae2d,1,12),(0x2d2479eb,1,45),(0x152bbd2,1,50),(0x7d961,2,2),(0xfb026,2,3),(0xfb17b,2,4),(0xfaf7c,2,5),(0xfaffb,2,6),(0xfadc1,2,7),(0xfb45d,2,8),(0xfadce,2,9),(0xfac23,2,10),(0xfb1fa,2,11),(0xfaf68,2,12),(0x7d81d,3,3),(0xfb046,3,4),(0x1039c864,3,5),(0xfb022,3,6),(0xfb00a,3,7),(0xfb042,3,8),(0xfb040,3,9),(0xfb025,3,10),(0xfb02c,3,11),(0xfb03d,3,12),(0x6b34243f,3,13),(0x157b2fdf,3,25),(0x19bc9e59,3,28),(0xbf876ee,3,30),(0x4ca3c59,3,32),(0xbeabc64,3,35),(0x53fe430,3,40),(0x743681d,3,44),(0x1cc03d20,3,48),(0x7d8a5,4,4),(0xfb093,4,5),(0xfb108,4,6),(0xfb1a5,4,7),(0xfb559,4,8),(0xfaba7,4,9),(0xfb095,4,10),(0xfaaf0,4,11),(0xfacf3,4,12),(0x7d75a,5,5),(0xfadf5,5,6),(0xfb029,5,7),(0xfabe9,5,8),(0xfb088,5,9),(0xfb401,5,10),(0xfb004,5,11),(0xfb312,5,12),(0x7d5b1,6,6),(0xfb0d1,6,7),(0xfae21,6,8),(0xfb225,6,9),(0xfb423,6,10),(0xfad6e,6,11),(0xfb257,6,12),(0x256485,6,40),(0x531a0215,6,44),(0x647cfb7f,6,52),(0x91c2ca2f,6,53),(0x7d865,7,7),(0xfad87,7,8),(0xfb2f2,7,9),(0xfaf83,7,10),(0xfb0b8,7,11),(0xfb22d,7,12),(0x21cc294d,7,29),(0x7d9eb,8,8),(0xfa7b6,8,9),(0xfae24,8,10),(0xfaf83,8,11),(0xfb23d,8,12),(0x7d998,9,9),(0xfb5c2,9,10),(0xfb307,9,11),(0xfb17e,9,12),(0x1c91974c,9,52),(0x7d5e3,10,10),(0xfb351,10,11),(0xfb14f,10,12),(0x7d877,11,11),(0xfae5c,11,12),(0x7d5e0,12,12),(0x32b4e39d,12,44),(0x45e55e35,12,53),(0xa0f2cf2,13,29),(0x1c4e468c,13,45),(0x28da841a,13,49),(0x360b812c,13,51),(0x238b2c7,13,52),(0x236edbe,14,52),(0x1f0c0ad,16,29),(0x19c6342,20,29),(0x5332d3,20,43),(0x3c3eb3c9,20,44),(0x12f864a1,20,45),(0x9a0ef57,20,53),(0x2d3c0585,24,45),(0x1273704e,25,36),(0x93db9d,25,40),(0x3b6c801,25,50),(0x619e501,25,52),(0x5e671d4,29,30),(0x1b8d763,29,37),(0x3c8b718,29,39),(0x7fc1e41,29,44),(0xde9f7f4,29,45),(0x1ae8d4a,29,52),(0x3e3502b,29,53),(0xb75c6b8,36,43),(0x12c187134,36,44),(0xde76dc7b,36,45),(0x1f8c3749,36,47),(0x29836750,36,53),(0xec5f810,37,53),(0x177585,40,47),(0x1f5693,40,51),(0x345dd19,43,49),(0x6ead243,43,50),(0x861667,43,52),(0x5f2c0531,44,49),(0x4a13d7f1,44,50),(0x5eec7717,44,51),(0x3dccc957,45,45),(0x30635219,45,47),(0x7d0e1025,45,49),(0x3aaecd90,45,50),(0x418e1c7,45,53),(0x3c30df0a,47,52),(0xcbf43c6,51,52),(0x8a43949,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd878d7,![0,0,1,0,-2,0,0,-1,-2,0,0,4,1]),(0x22db6f,![3,0,9,0,-23,3,3,-14,-19,-3,-3,40,5]),(0x5d59b,![19,-24,-9,0,-27,18,4,28,17,21,24,-38,-40]),(0x6dcf25e,![3,0,-1,1,-1,0,2,0,-4,0,1,1,0]),(0x86596,![25,-5,-6,6,-11,5,20,-2,-40,2,6,11,3]),(0x2a824,![18,-3,32,-7,-24,-40,-9,21,6,-22,1,21,-13]),(0x209a0c5,![1,-1,0,0,-1,-1,2,4,4,-1,1,-4,-3]),(0x36022,![7,-2,2,0,29,-17,-40,-6,13,6,7,-30,14]),(0x17412b,![9,31,20,0,-17,-24,-11,12,-19,-28,40,6,-1]),(7090,![26,-30,-24,0,-33,16,17,23,-39,40,25,6,-6]),(0x5a3e0,![9,-6,-24,0,25,10,-5,10,8,2,0,-40,-1]),(99,![28,36,10,0,-9,-28,-27,7,-25,-18,40,-19,16])]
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
theorem conclusion : AffineWireTree.Solves t1321 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1321

namespace W113Vega13.C08.N1324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,3092,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201350130012f06]⟩,⟨2,0x76116,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x2ded9,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,20995,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x136020130020304]⟩,⟨2,3473,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201320130012706]⟩,⟨2,0x1b143,0x1101001210001,[.raw 2 0x177ddfd 10 0x1330132013006012702]⟩,⟨2,76681,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,72348,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f0201310130012c06]⟩,⟨2,40768,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1324.length) := [(1839,0,0),(3382,0,1),(3880,0,2),(3786,0,3),(3062,0,4),(3843,0,5),(3831,0,6),(3912,0,7),(3588,0,8),(3888,0,9),(3836,0,10),(3192,0,11),(3198,0,12),(1977,1,1),(3446,1,2),(3578,1,3),(3924,1,4),(3471,1,5),(3413,1,6),(3438,1,7),(3680,1,8),(3430,1,9),(3646,1,10),(3758,1,11),(3978,1,12),(1743,1,40),(0x13a8d9,1,53),(0xa8ec0,1,54),(1881,2,2),(3569,2,3),(3406,2,4),(3640,2,5),(3840,2,6),(3579,2,7),(3572,2,8),(3846,2,9),(3621,2,10),(3497,2,11),(3208,2,12),(1758,3,3),(3727,3,4),(3536,3,5),(3627,3,6),(3595,3,7),(3559,3,8),(3590,3,9),(3565,3,10),(3618,3,11),(3538,3,12),(0x133c27,3,13),(0xb1f30,3,18),(0x5c28d,3,22),(28784,3,28),(0x19d6d3,3,35),(7308,3,43),(0x193c3,3,51),(0xa737d,3,55),(2000,4,4),(3607,4,5),(3131,4,6),(3440,4,7),(3592,4,8),(3378,4,9),(3752,4,10),(3662,4,11),(4602,4,12),(1792,5,5),(3697,5,6),(3639,5,7),(3597,5,8),(3587,5,9),(3464,5,10),(3716,5,11),(3346,5,12),(2007,6,6),(3870,6,7),(3633,6,8),(3865,6,9),(3819,6,10),(3249,6,11),(2948,6,12),(1962,7,7),(3726,7,8),(3616,7,9),(3553,7,10),(3515,7,11),(2989,7,12),(1846,8,8),(3502,8,9),(3508,8,10),(3736,8,11),(3500,8,12),(1923,9,9),(3746,9,10),(3298,9,11),(3162,9,12),(0x346afe,9,52),(2031,10,10),(2972,10,11),(3403,10,12),(0x5b027,10,52),(2291,11,11),(4187,11,12),(2465,12,12),(37482,12,43),(0x16e99c,12,44),(18421,13,43),(0x92c3b,13,45),(0x292d1,13,46),(0x2416b,13,49),(0x3abce,13,51),(0x1c713,13,52),(0x7ed0c,14,52),(7308,20,43),(4230,21,52),(90353,22,52),(10655,23,43),(12908,24,29),(0x28a83,24,45),(0x31426,25,50),(9239,25,54),(5481,28,52),(31735,29,31),(0x1a203,29,32),(91093,29,36),(0x29b09,29,39),(10179,29,40),(18508,29,43),(27603,29,45),(21094,29,46),(77018,29,49),(26606,32,47),(0x232ae,32,52),(0x42654,32,55),(0x8fccc,35,50),(0x2dda5,35,52),(0x11d1e8,35,53),(0x34c23,36,43),(0x70dbe5,36,44),(0x2ff8e7,36,45),(0x171a02,36,55),(0x1463f9,39,39),(648,39,40),(702,40,43),(6670,40,44),(20513,40,48),(14479,40,55),(11990,41,52),(44563,43,45),(94391,43,49),(89213,43,50),(40204,43,52),(36438,43,53),(0xb963b,44,47),(0x202bbb,44,50),(0x12d749,44,53),(0x659f3,44,54),(0x8bf16,45,45),(0xd57aa,45,47),(0x1e2028,45,49),(0x22b20f,45,50),(0x10e170,45,53),(0x6fa4d,49,55),(0x81832,50,55),(0x45754,51,52),(0x26a2b,51,55),(0x2cc73,52,55),(0xe84c6,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21908,![2,-4,0,0,-2,1,0,1,0,3,3,-2,-3]),(313,![4,-16,32,0,-10,2,-3,-40,-26,22,-12,12,22]),(373,![3,-13,6,0,-29,14,5,18,10,-3,-38,40,-26]),(583,![20,-14,12,0,-21,3,22,12,-2,16,13,-27,-40]),(1026,![2,-19,9,0,1,-1,21,-14,-40,19,5,12,21])]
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
theorem conclusion : AffineWireTree.Solves t1324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1324

namespace W113Vega13.C08.N1325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x444f4a144d3429d99670,0x1000200111100,[.raw 2 0x1fff55f 12 0x131020137012f012c020708]⟩,⟨2,0xcafc3842be98b74ff334,0x1000100111200,[.raw 2 0x1fdf57f 10 0x131020130012f012c06]⟩,⟨2,0x1bbf38c741ba611385d4,0x1001010111102,[.raw 2 0x1f7755f 31 0x122b032804a623461f1e1a01dc18461628121e116e0e01c80304f117013702]⟩,⟨2,0x37bc415a39c2a8ae4668,0x1000210111100,[.raw 2 0x1ff755f 12 0x1310207040137012f012c06]⟩,⟨2,0x5cdac494e76e0386ada0,0x1001210110100,[.raw 2 0x1f775df 39 0x323701af36323401af3001962f01af2e192d012b042902260a1d018c180a0d02c51b0137020304]⟩,⟨2,0x61ca5a91f18ab281f0,0x100100211100,[.raw 2 0x37dfd5f 34 0x12e0219370196357d341933019630322f642d0428192701263223281d141501e11b]⟩,⟨2,0xa52b26d73b9e9cc3420,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x136012f012e060130020304]⟩,⟨2,0xa7097cc81f792571f44,0x1001010210001,[.raw 2 0x1f77dfd 17 0x1934012b012619070137012d012c020208]⟩,⟨2,0x2270b781c2b300eed24c,0x1001010110002,[.raw 2 0x1f775ff 15 0x1934012b0126190701370203020206]⟩,⟨2,0x24ca676de6156682ae30,0x1001010110102,[.raw 2 0x1f775df 28 0x1963401962e0d2b012a07260a1a3c183c153c0e02c5130137020304]⟩,⟨2,0x247f28fb4fdca6c1cdd0,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1350130012f06012e02]⟩,⟨2,0x88c97088e5b75ad46230,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201350130012f06]⟩,⟨2,0x9d6edc018c4b3d28b50,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x550dae8b605db73d1154,0x110101010002,[.raw 2 0x35dddff 15 0x1937012b0126190701340203020206]⟩,⟨2,0x11d3677add4632a9811c,0x110101011002,[.raw 2 0x35ddd7f 15 0x1937012b0126320319090134020204]⟩,⟨2,0x2b9418a2db8c93dc465c,0x110101001112,[.raw 2 0x35ddf57 15 0x13702030202061934012b01261907]⟩,⟨2,0x11636af9ca16961594d8,0x1021010000111,[.raw 2 0x1f77fd5 15 0x12f021937192d192c012b0126190b]⟩,⟨2,0x4888c1406f379535bf4c,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0xc9ea079a09c46983d28,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x136020130020304]⟩,⟨2,0xcfba8b8ac2ab7d3ebc0,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x440704efc4ff0a03044,0x110011001211,[.raw 2 0x35f5f75 12 0x1300203040136012f012e06]⟩,⟨2,0x16f1dd8cd004fd528880,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x2d5ec449aa701297df94,0x110012001111,[.raw 2 0x35f7f55 8 0x130020304013602]⟩,⟨2,0x227307768d4c7351e1a8,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x136020137012f012e020702030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1325.length) := [(0x3ad51bff735fcd0d7958,3,40),(0x4bdd53dc7d4863220182,9,40),(0xeeea08bba065c3ee608,13,13),(0x181d14b35b617d1f6ee0,13,43),(0xadf6f3187cf2bc209374,13,45),(0x7c46e7e26a355e571850,13,46),(0x33d7a7ff85b9d0872ff68,13,49),(0x1e8bce6b21268dd5e0270,13,50),(0x7d3020609653a3a8f5a0,14,14),(0x64e29013964b28088e38,14,48),(0x5b65350496ba31d394c0,17,50),(0x3864bdf09d0182233b08,18,44),(0x14ea0176ca40af6060fb8,18,45),(0x23787bb650fbf79c03774,19,45),(0xb07cc2ae80ae65b1efbc,21,52),(0x8fa4f94bbc7227f0e66c,22,45),(0xf80cd8dbbf3cb71fded0,24,35),(0x73221e42b60269459f8,24,40),(0x1a7c0340d380f34a3004,24,43),(0x15ead7fb32cb07c6065c8,24,46),(0x149f697fa0067a858c60c,24,55),(0x1e74512c258e4dce7208,25,45),(0x10ad354ce343d92e15a2c,25,50),(0xaf0bb7ee1ce2cb379c78,25,51),(0x19f77b7848582d6595564,25,52),(0xc013e54c9d79525e8994,25,55),(0x49fe190cdb27f69fbfd4,26,45),(0xea792909f1f49f049e90,27,52),(0x14472a9a8b9bfb556fc50,27,55),(0x36e7d9fdacc1d77851450,29,44),(0xd5d1540bd1be4c4f2ed0,29,52),(0x2a771c4ef12edc9702328,29,55),(0x5c9ab65ae00268a88dbc,30,47),(0x144c1343e5910545c4270,31,48),(0x8be7453bb3fbe76b9d20,32,53),(0x17fe5728a7d220445ca0c,32,55),(0xffd7e18b3c07e47e5f3c,33,45),(0xbf54b1ac947c73b4a,38,38),(0x2d29770b9e882d5401a0,38,39),(0xcebd8741b8ce341d68,38,40),(0x156ae510c4dfcbef435a,38,47),(0x17aa161df2a6c32cfd38,38,51),(0x3ee76f4b7c746e2e31ec,38,52),(0x6c8004be794b1428c70,38,53),(0x594df32120d99a90dc6,38,54),(0x3167bfeac0faa0f439e06,39,39),(0x11fc1444e8326e971009,39,40),(0x1289fc8708e9fc2dbd5,40,43),(0xc3bb9aaf5b31b5baef3,40,44),(0x317c76044bc52df24ff7,40,48),(0x6df328887c6f1f606e0,41,44),(0xf5e1e000215f2796de2,41,45),(0xa9b2239d6e34ea06518,42,44),(0x2a7f97a3776d3e31524,43,43),(0x258a4ce6249e218f112a,43,44),(0x50c38776259cff88107a,43,45),(0x290541cfe1448ff45110,43,50),(0x3b5e18f43a0e2fdf5700,43,52),(0x2ccf4c06f0773d311a20,43,53),(0xaafe150a7f17321a8150,43,55),(0x179f4589efdd0b3e17c86,44,50),(0x10503aee806fa65f56cfa,45,45),(0x7052001620e7c60d2379e,46,49),(0xe11f37842a7856110886,46,50),(0x471dbbad6b3f20f38c42e,47,52),(0x17ca46c38bf1de7f19c72,48,52),(0xfa1595efb041c9ec3320,48,55),(0x1d14fb25d967c0745369c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1325

namespace W113Vega13.C08.N1326
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1326.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,3151,0x1001100111200,[.raw 2 0x1f5f57f 8 0x131020904013002]⟩,⟨2,0x7869e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x131020130020904]⟩,⟨2,0x21a43,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013002]⟩,⟨2,1036,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201350130012f06]⟩,⟨2,12284,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1350130012f06012e02]⟩,⟨2,82105,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013502]⟩,⟨2,0x1987d,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,44547,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f0201350130012e06]⟩,⟨2,60313,0x1101001210001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,60983,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1326.length) := [(1856,0,0),(1373,0,1),(2267,0,2),(2004,0,3),(3860,0,4),(2202,0,5),(1938,0,6),(2246,0,7),(2071,0,8),(1921,0,9),(1699,0,10),(2309,0,11),(1821,0,12),(578,1,1),(3276,1,2),(2673,1,3),(1757,1,4),(3077,1,5),(2397,1,6),(3031,1,7),(2556,1,8),(2208,1,9),(1880,1,10),(3300,1,11),(2346,1,12),(15772,1,40),(0x111ecd,1,45),(1063,2,2),(2623,2,3),(2250,2,4),(2269,2,5),(2448,2,6),(2261,2,7),(2574,2,8),(2607,2,9),(2897,2,10),(2061,2,11),(2717,2,12),(1240,3,3),(2015,3,4),(2500,3,5),(2517,3,6),(2498,3,7),(2483,3,8),(2512,3,9),(2536,3,10),(2502,3,11),(2524,3,12),(4112,3,43),(0xe6050,3,45),(0x11b28c,3,51),(1744,4,4),(2141,4,5),(2262,4,6),(1980,4,7),(1925,4,8),(2194,4,9),(1913,4,10),(2227,4,11),(1981,4,12),(1169,5,5),(2559,5,6),(2358,5,7),(2539,5,8),(2612,5,9),(2790,5,10),(2234,5,11),(2642,5,12),(1205,6,6),(2686,6,7),(2636,6,8),(2381,6,9),(2491,6,10),(2591,6,11),(2473,6,12),(0x7f831,6,52),(1173,7,7),(2515,7,8),(2754,7,9),(2843,7,10),(2297,7,11),(2658,7,12),(0x5ea13,7,29),(1221,8,8),(2618,8,9),(2541,8,10),(2563,8,11),(2566,8,12),(1147,9,9),(2370,9,10),(2698,9,11),(2403,9,12),(0x33c112,9,52),(0xf3aa6,9,53),(1111,10,10),(2946,10,11),(2368,10,12),(1073,11,11),(2714,11,12),(1233,12,12),(0x3710d7,12,44),(0x3e128d,12,45),(13613,13,29),(5407,13,32),(1865,13,43),(0x8963d,13,45),(0x8e131,13,49),(0x3df20,13,51),(66155,13,52),(0x7653a,13,53),(0x75bbf,13,54),(0x78404,14,52),(32348,15,54),(14926,16,45),(0x3033c,18,54),(0x2215f,20,44),(49084,20,45),(0x1b392,23,45),(0x3e18c,23,54),(20032,24,32),(0x6e2c1,24,36),(5733,24,43),(0x24526,24,45),(0x2de42,24,49),(66687,24,52),(41228,24,53),(0xbca00,25,36),(10753,25,40),(0x1b6d4,25,50),(95347,25,52),(77684,25,53),(0x1d314,28,54),(89252,29,36),(0x333a0,29,39),(4699,29,40),(10176,29,43),(0x32977,29,48),(70892,31,44),(0x33013,31,54),(24924,32,47),(53768,33,45),(5393,35,40),(0xa7825,35,52),(0x14028f,35,53),(0x3579f,36,43),(0x55e3e1,36,44),(57256,36,45),(0x44a1a,36,47),(0x5371c,37,44),(0x90746,37,54),(403,38,39),(0x195efb,39,39),(23065,40,47),(5938,40,48),(3105,40,54),(1768,43,43),(75972,43,45),(4396,43,49),(0x22168,43,50),(19096,43,52),(0x18f0a,43,53),(0x2a335,44,47),(0x23aa3c,44,50),(0x4c24a,44,52),(0x210b78,44,53),(0x25419e,45,49),(0x18b103,45,50),(0x262db,48,52),(0x4ee7b,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36724,![2,-4,-2,0,-2,2,2,4,1,0,4,-4,-4]),(579,![6,-1,10,0,-40,5,29,-12,-14,27,4,10,10]),(490,![17,40,-25,0,7,-15,4,-15,1,11,22,-23,10])]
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
theorem conclusion : AffineWireTree.Solves t1326 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1326

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1326 : AffineWireTree.Solves t1326 goal := N1326.conclusion
theorem solve1325 : AffineWireTree.Solves t1325 goal := N1325.conclusion
theorem solve1324 : AffineWireTree.Solves t1324 goal := N1324.conclusion
theorem solve1323 : AffineWireTree.Solves t1323 goal := AffineWireTree.combine t1323 l1323 goal solve1324 solve1325
theorem solve1322 : AffineWireTree.Solves t1322 goal := AffineWireTree.combine t1322 l1322 goal solve1323 solve1326
theorem solve1321 : AffineWireTree.Solves t1321 goal := N1321.conclusion
theorem solve1320 : AffineWireTree.Solves t1320 goal := AffineWireTree.combine t1320 l1320 goal solve1321 solve1322
theorem solve1319 : AffineWireTree.Solves t1319 goal := N1319.conclusion
theorem solve1318 : AffineWireTree.Solves t1318 goal := N1318.conclusion
theorem solve1317 : AffineWireTree.Solves t1317 goal := N1317.conclusion
theorem solve1316 : AffineWireTree.Solves t1316 goal := AffineWireTree.combine t1316 l1316 goal solve1317 solve1318
theorem solve1315 : AffineWireTree.Solves t1315 goal := N1315.conclusion
theorem solve1314 : AffineWireTree.Solves t1314 goal := N1314.conclusion
theorem solve1313 : AffineWireTree.Solves t1313 goal := N1313.conclusion
theorem solve1312 : AffineWireTree.Solves t1312 goal := AffineWireTree.combine t1312 l1312 goal solve1313 solve1314
theorem solve1311 : AffineWireTree.Solves t1311 goal := AffineWireTree.combine t1311 l1311 goal solve1312 solve1315
theorem solve1310 : AffineWireTree.Solves t1310 goal := N1310.conclusion
theorem solve1309 : AffineWireTree.Solves t1309 goal := AffineWireTree.combine t1309 l1309 goal solve1310 solve1311
theorem solve1308 : AffineWireTree.Solves t1308 goal := AffineWireTree.combine t1308 l1308 goal solve1309 solve1316
theorem solve1307 : AffineWireTree.Solves t1307 goal := AffineWireTree.combine t1307 l1307 goal solve1308 solve1319
theorem solve1306 : AffineWireTree.Solves t1306 goal := N1306.conclusion
theorem solve1305 : AffineWireTree.Solves t1305 goal := N1305.conclusion
theorem solve1304 : AffineWireTree.Solves t1304 goal := N1304.conclusion
theorem solve1303 : AffineWireTree.Solves t1303 goal := AffineWireTree.combine t1303 l1303 goal solve1304 solve1305
theorem solve1302 : AffineWireTree.Solves t1302 goal := AffineWireTree.combine t1302 l1302 goal solve1303 solve1306
theorem solve1301 : AffineWireTree.Solves t1301 goal := AffineWireTree.combine t1301 l1301 goal solve1302 solve1307
theorem solve1300 : AffineWireTree.Solves t1300 goal := N1300.conclusion
theorem solve1299 : AffineWireTree.Solves t1299 goal := N1299.conclusion
theorem solve1298 : AffineWireTree.Solves t1298 goal := N1298.conclusion
theorem solve1297 : AffineWireTree.Solves t1297 goal := AffineWireTree.combine t1297 l1297 goal solve1298 solve1299
theorem solve1296 : AffineWireTree.Solves t1296 goal := AffineWireTree.combine t1296 l1296 goal solve1297 solve1300
theorem solve1295 : AffineWireTree.Solves t1295 goal := AffineWireTree.combine t1295 l1295 goal solve1296 solve1301
theorem solve1294 : AffineWireTree.Solves t1294 goal := N1294.conclusion
theorem solve1293 : AffineWireTree.Solves t1293 goal := AffineWireTree.combine t1293 l1293 goal solve1294 solve1295
theorem solve1292 : AffineWireTree.Solves t1292 goal := N1292.conclusion
theorem solve1291 : AffineWireTree.Solves t1291 goal := N1291.conclusion
theorem solve1290 : AffineWireTree.Solves t1290 goal := N1290.conclusion
theorem solve1289 : AffineWireTree.Solves t1289 goal := AffineWireTree.combine t1289 l1289 goal solve1290 solve1291
theorem solve1288 : AffineWireTree.Solves t1288 goal := AffineWireTree.combine t1288 l1288 goal solve1289 solve1292
theorem solve1287 : AffineWireTree.Solves t1287 goal := N1287.conclusion
theorem solve1286 : AffineWireTree.Solves t1286 goal := N1286.conclusion
theorem solve1285 : AffineWireTree.Solves t1285 goal := AffineWireTree.combine t1285 l1285 goal solve1286 solve1287
theorem solve1284 : AffineWireTree.Solves t1284 goal := N1284.conclusion
theorem solve1283 : AffineWireTree.Solves t1283 goal := AffineWireTree.combine t1283 l1283 goal solve1284 solve1285
theorem solve1282 : AffineWireTree.Solves t1282 goal := AffineWireTree.combine t1282 l1282 goal solve1283 solve1288
theorem solve1281 : AffineWireTree.Solves t1281 goal := AffineWireTree.combine t1281 l1281 goal solve1282 solve1293
theorem solve1280 : AffineWireTree.Solves t1280 goal := N1280.conclusion
theorem solve1279 : AffineWireTree.Solves t1279 goal := N1279.conclusion
theorem solve1278 : AffineWireTree.Solves t1278 goal := AffineWireTree.combine t1278 l1278 goal solve1279 solve1280
theorem solve1277 : AffineWireTree.Solves t1277 goal := AffineWireTree.combine t1277 l1277 goal solve1278 solve1281
theorem solve1276 : AffineWireTree.Solves t1276 goal := N1276.conclusion
theorem solve1275 : AffineWireTree.Solves t1275 goal := N1275.conclusion
theorem solve1274 : AffineWireTree.Solves t1274 goal := AffineWireTree.combine t1274 l1274 goal solve1275 solve1276
theorem solve1273 : AffineWireTree.Solves t1273 goal := N1273.conclusion
theorem solve1272 : AffineWireTree.Solves t1272 goal := AffineWireTree.combine t1272 l1272 goal solve1273 solve1274
theorem solve1271 : AffineWireTree.Solves t1271 goal := AffineWireTree.combine t1271 l1271 goal solve1272 solve1277
theorem solve1270 : AffineWireTree.Solves t1270 goal := AffineWireTree.combine t1270 l1270 goal solve1271 solve1320
theorem solve1269 : AffineWireTree.Solves t1269 goal := N1269.conclusion
theorem solve1268 : AffineWireTree.Solves t1268 goal := N1268.conclusion
theorem solve1267 : AffineWireTree.Solves t1267 goal := N1267.conclusion
theorem solve1266 : AffineWireTree.Solves t1266 goal := N1266.conclusion
theorem solve1265 : AffineWireTree.Solves t1265 goal := N1265.conclusion
theorem solve1264 : AffineWireTree.Solves t1264 goal := AffineWireTree.combine t1264 l1264 goal solve1265 solve1266
theorem solve1263 : AffineWireTree.Solves t1263 goal := N1263.conclusion
theorem solve1262 : AffineWireTree.Solves t1262 goal := AffineWireTree.combine t1262 l1262 goal solve1263 solve1264
theorem solve1261 : AffineWireTree.Solves t1261 goal := N1261.conclusion
theorem solve1260 : AffineWireTree.Solves t1260 goal := AffineWireTree.combine t1260 l1260 goal solve1261 solve1262
theorem solve1259 : AffineWireTree.Solves t1259 goal := AffineWireTree.combine t1259 l1259 goal solve1260 solve1267
theorem solve1258 : AffineWireTree.Solves t1258 goal := N1258.conclusion
theorem solve1257 : AffineWireTree.Solves t1257 goal := N1257.conclusion
theorem solve1256 : AffineWireTree.Solves t1256 goal := AffineWireTree.combine t1256 l1256 goal solve1257 solve1258
theorem solve1255 : AffineWireTree.Solves t1255 goal := N1255.conclusion
theorem solve1254 : AffineWireTree.Solves t1254 goal := N1254.conclusion
theorem solve1253 : AffineWireTree.Solves t1253 goal := N1253.conclusion
theorem solve1252 : AffineWireTree.Solves t1252 goal := AffineWireTree.combine t1252 l1252 goal solve1253 solve1254
theorem solve1251 : AffineWireTree.Solves t1251 goal := N1251.conclusion
theorem solve1250 : AffineWireTree.Solves t1250 goal := AffineWireTree.combine t1250 l1250 goal solve1251 solve1252
theorem solve1249 : AffineWireTree.Solves t1249 goal := N1249.conclusion
theorem solve1248 : AffineWireTree.Solves t1248 goal := AffineWireTree.combine t1248 l1248 goal solve1249 solve1250
theorem solve1247 : AffineWireTree.Solves t1247 goal := N1247.conclusion
theorem solve1246 : AffineWireTree.Solves t1246 goal := AffineWireTree.combine t1246 l1246 goal solve1247 solve1248
theorem solve1245 : AffineWireTree.Solves t1245 goal := AffineWireTree.combine t1245 l1245 goal solve1246 solve1255
theorem solve1244 : AffineWireTree.Solves t1244 goal := AffineWireTree.combine t1244 l1244 goal solve1245 solve1256
theorem solve1243 : AffineWireTree.Solves t1243 goal := N1243.conclusion
theorem solve1242 : AffineWireTree.Solves t1242 goal := N1242.conclusion
theorem solve1241 : AffineWireTree.Solves t1241 goal := AffineWireTree.combine t1241 l1241 goal solve1242 solve1243
theorem solve1240 : AffineWireTree.Solves t1240 goal := AffineWireTree.combine t1240 l1240 goal solve1241 solve1244
theorem solve1239 : AffineWireTree.Solves t1239 goal := AffineWireTree.combine t1239 l1239 goal solve1240 solve1259
theorem solve1238 : AffineWireTree.Solves t1238 goal := AffineWireTree.combine t1238 l1238 goal solve1239 solve1268
theorem solve1237 : AffineWireTree.Solves t1237 goal := AffineWireTree.combine t1237 l1237 goal solve1238 solve1269
theorem solve1236 : AffineWireTree.Solves t1236 goal := N1236.conclusion
theorem solve1235 : AffineWireTree.Solves t1235 goal := N1235.conclusion
theorem solve1234 : AffineWireTree.Solves t1234 goal := AffineWireTree.combine t1234 l1234 goal solve1235 solve1236
theorem solve1233 : AffineWireTree.Solves t1233 goal := N1233.conclusion
theorem solve1232 : AffineWireTree.Solves t1232 goal := N1232.conclusion
theorem solve1231 : AffineWireTree.Solves t1231 goal := N1231.conclusion
theorem solve1230 : AffineWireTree.Solves t1230 goal := AffineWireTree.combine t1230 l1230 goal solve1231 solve1232
theorem solve1229 : AffineWireTree.Solves t1229 goal := AffineWireTree.combine t1229 l1229 goal solve1230 solve1233
theorem solve1228 : AffineWireTree.Solves t1228 goal := AffineWireTree.combine t1228 l1228 goal solve1229 solve1234
theorem solve1227 : AffineWireTree.Solves t1227 goal := N1227.conclusion
theorem solve1226 : AffineWireTree.Solves t1226 goal := N1226.conclusion
theorem solve1225 : AffineWireTree.Solves t1225 goal := N1225.conclusion
theorem solve1224 : AffineWireTree.Solves t1224 goal := AffineWireTree.combine t1224 l1224 goal solve1225 solve1226
theorem solve1223 : AffineWireTree.Solves t1223 goal := AffineWireTree.combine t1223 l1223 goal solve1224 solve1227
theorem solve1222 : AffineWireTree.Solves t1222 goal := AffineWireTree.combine t1222 l1222 goal solve1223 solve1228
theorem solve1221 : AffineWireTree.Solves t1221 goal := N1221.conclusion
theorem solve1220 : AffineWireTree.Solves t1220 goal := AffineWireTree.combine t1220 l1220 goal solve1221 solve1222
theorem solve1219 : AffineWireTree.Solves t1219 goal := AffineWireTree.combine t1219 l1219 goal solve1220 solve1237
theorem solve1218 : AffineWireTree.Solves t1218 goal := AffineWireTree.combine t1218 l1218 goal solve1219 solve1270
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
    have v1214 : Valid t1214 x := by
      refine push_valid 38 t1213 ⟨l1213, false⟩ x v1213 ?_
      change 0 ≤ evalLinear l1213 x
      rw [e1213]
      exact hpos 2364 (by decide)
    have e1214 : evalLinear l1214 x = signedMass w 5767 := eval_mask w 5767 l1214 (by decide +kernel)
    have v1215 : Valid t1215 x := by
      refine push_valid 38 t1214 ⟨l1214, false⟩ x v1214 ?_
      change 0 ≤ evalLinear l1214 x
      rw [e1214]
      exact hpos 5767 (by decide)
    have e1215 : evalLinear l1215 x = signedMass w 3271 := eval_mask w 3271 l1215 (by decide +kernel)
    have v1216 : Valid t1216 x := by
      refine push_valid 38 t1215 ⟨l1215, false⟩ x v1215 ?_
      change 0 ≤ evalLinear l1215 x
      rw [e1215]
      exact hpos 3271 (by decide)
    have e1216 : evalLinear l1216 x = signedMass w 4412 := eval_mask w 4412 l1216 (by decide +kernel)
    have v1217 : Valid t1217 x := by
      refine push_valid 38 t1216 ⟨l1216, false⟩ x v1216 ?_
      change 0 ≤ evalLinear l1216 x
      rw [e1216]
      exact hpos 4412 (by decide)
    have e1217 : evalLinear l1217 x = signedMass w 6968 := eval_mask w 6968 l1217 (by decide +kernel)
    have v1218 : Valid t1218 x := by
      refine push_valid 38 t1217 ⟨l1217, false⟩ x v1217 ?_
      change 0 ≤ evalLinear l1217 x
      rw [e1217]
      exact hpos 6968 (by decide)
    exact solve1218 x (fun j => hw.nonneg _) (weights_mass w hw) v1218
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
