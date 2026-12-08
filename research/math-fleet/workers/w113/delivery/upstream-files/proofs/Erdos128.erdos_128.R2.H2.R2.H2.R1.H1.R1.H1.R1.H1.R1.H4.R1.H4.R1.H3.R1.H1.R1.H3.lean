import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t12107 := AffineClosure.positive t12106 l12106
def l12107 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t13701 := AffineClosure.negative t12107 l12107
def l13701 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t13702 := AffineClosure.positive t13701 l13701
def l13702 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13703 := AffineClosure.positive t13702 l13702
def l13703 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13704 := AffineClosure.positive t13703 l13703
def t13705 := AffineClosure.negative t13703 l13703
def l13705 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t13706 := AffineClosure.positive t13705 l13705
def t13707 := AffineClosure.negative t13705 l13705
def l13707 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13708 := AffineClosure.positive t13707 l13707
def t13709 := AffineClosure.negative t13707 l13707
def t13710 := AffineClosure.negative t13702 l13702
def l13710 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13711 := AffineClosure.positive t13710 l13710
def l13711 : Linear 13 := ![1,-1,-1,-1,-1,1,1,-1,1,1,-1,1,-1]
def t13712 := AffineClosure.positive t13711 l13711
def l13712 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13713 := AffineClosure.positive t13712 l13712
def t13714 := AffineClosure.negative t13712 l13712
def l13714 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13715 := AffineClosure.positive t13714 l13714
def t13716 := AffineClosure.negative t13714 l13714
def t13717 := AffineClosure.negative t13711 l13711
def l13717 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,1,1,-1,1,1,1]
def t13718 := AffineClosure.positive t13717 l13717
def l13718 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13719 := AffineClosure.positive t13718 l13718
def l13719 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13720 := AffineClosure.positive t13719 l13719
def l13720 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13721 := AffineClosure.positive t13720 l13720
def t13722 := AffineClosure.negative t13720 l13720
def l13722 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13723 := AffineClosure.positive t13722 l13722
def t13724 := AffineClosure.negative t13722 l13722
def t13725 := AffineClosure.negative t13719 l13719
def t13726 := AffineClosure.negative t13718 l13718
def l13726 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t13727 := AffineClosure.positive t13726 l13726
def l13727 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13728 := AffineClosure.positive t13727 l13727
def l13728 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t13729 := AffineClosure.positive t13728 l13728
def l13729 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t13730 := AffineClosure.positive t13729 l13729
def t13731 := AffineClosure.negative t13729 l13729
def l13731 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13732 := AffineClosure.positive t13731 l13731
def l13732 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13733 := AffineClosure.positive t13732 l13732
def t13734 := AffineClosure.negative t13732 l13732
def t13735 := AffineClosure.negative t13731 l13731
def t13736 := AffineClosure.negative t13728 l13728
def t13737 := AffineClosure.negative t13727 l13727
def t13738 := AffineClosure.negative t13726 l13726
def l13738 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13739 := AffineClosure.positive t13738 l13738
def t13740 := AffineClosure.negative t13738 l13738
def t13741 := AffineClosure.negative t13717 l13717
def l13741 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13742 := AffineClosure.positive t13741 l13741
def l13742 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13743 := AffineClosure.positive t13742 l13742
def l13743 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13744 := AffineClosure.positive t13743 l13743
def t13745 := AffineClosure.negative t13743 l13743
def t13746 := AffineClosure.negative t13742 l13742
def t13747 := AffineClosure.negative t13741 l13741
def l13747 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,-1,1]
def t13748 := AffineClosure.positive t13747 l13747
def l13748 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13749 := AffineClosure.positive t13748 l13748
def t13750 := AffineClosure.negative t13748 l13748
def t13751 := AffineClosure.negative t13747 l13747
def l13751 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1,1]
def t13752 := AffineClosure.positive t13751 l13751
def t13753 := AffineClosure.negative t13751 l13751
def l13753 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13754 := AffineClosure.positive t13753 l13753
def t13755 := AffineClosure.negative t13753 l13753
def t13756 := AffineClosure.negative t13710 l13710
def l13756 : Linear 13 := ![-1,-1,-1,1,-1,1,1,1,-1,1,-1,-1,1]
def t13757 := AffineClosure.positive t13756 l13756
def l13757 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t13758 := AffineClosure.positive t13757 l13757
def l13758 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13759 := AffineClosure.positive t13758 l13758
def t13760 := AffineClosure.negative t13758 l13758
def l13760 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13761 := AffineClosure.positive t13760 l13760
def t13762 := AffineClosure.negative t13760 l13760
def l13762 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13763 := AffineClosure.positive t13762 l13762
def t13764 := AffineClosure.negative t13762 l13762
def t13765 := AffineClosure.negative t13757 l13757
def l13765 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13766 := AffineClosure.positive t13765 l13765
def t13767 := AffineClosure.negative t13765 l13765
def t13768 := AffineClosure.negative t13756 l13756
def l13768 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13769 := AffineClosure.positive t13768 l13768
def t13770 := AffineClosure.negative t13768 l13768
def l13770 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13771 := AffineClosure.positive t13770 l13770
def l13771 : Linear 13 := ![-1,1,-1,-1,-1,1,-1,1,-1,-1,1,1,1]
def t13772 := AffineClosure.positive t13771 l13771
def t13773 := AffineClosure.negative t13771 l13771
def t13774 := AffineClosure.negative t13770 l13770
end W113Vega13.C00

namespace W113Vega13.C00.N13704
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13704.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa3e209a2213040,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13302012d020904]⟩,⟨2,0x6721256f3574c0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13302012b020b04]⟩,⟨2,0x67218d1bdc6a00,0x2100100111100,[.raw 2 0x37df55f 8 0x133020b04012b02]⟩,⟨2,0x6ecd70ff522e00,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020904012d02]⟩,⟨2,0xb6f33d766c56c0,0x1001102111000,[.raw 2 0x1f5f57f 14 0x1340131012f012c012b0a012d02]⟩,⟨2,0x3532a4ff24aa16,0x110101010021,[.raw 2 0x35dddfd 25 0xa3305320531052e0f2d052b0a241422081d02191915013402]⟩,⟨2,0x3a8d077044ebea,0x110101012001,[.raw 2 0x35dddfd 10 0x131012f012d06013402]⟩,⟨2,0xfdcc7403767400,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d0201340131012f012c012b0a]⟩,⟨2,0x6375e504e9bc0,0x110010201110,[.raw 2 0x35f7f57 16 0x1340131012d022208012f012c012b06]⟩,⟨2,0x367a9ade797280,0x1001010101120,[.raw 2 0x1f7775f 25 0x134020a3305320531052e0f2d052b0a241422081d02191915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13704.length) := [(0x573faaf55aac1c0,7,48),(0xd1cb96878ec2200,9,34),(0x1431f833d007980,9,50),(0x3ecb3fde101dc80,11,13),(0x16939c9d40b4180,11,14),(0x17914f3cbf84a140,11,35),(0x70dc3052f481500,11,50),(0x19cb0ea6013a4ea0,11,51),(0x1e4d0644e3480,13,43),(0x34033ec7be7d86,13,52),(0x23912065b13df40,14,43),(0xcfe777ac7bc9c0,14,50),(0x17b41acaef3db80,16,35),(0xbc4bb6687269fc,16,52),(0x27b2de189a68e00,17,34),(0x26c066bdcc58c0,17,50),(0x136e9f00470100,18,29),(0x20018745fc6e880,18,35),(0x1a514dca4364980,19,47),(0x1bb597d7efc6d88,19,49),(0x32e8f7118e73e8,19,52),(0x195542a86bfb94a,20,49),(0x471c3aac83d8a4,21,49),(0x15f5ebc290203ce,21,52),(0xf175edb78c32f2,23,49),(0x279bd877ebda80,24,25),(0x44020174645f440,24,34),(0x2151a2075056880,24,36),(0x1b22bf0ad963340,24,43),(0xfc5e37d17a51c0,24,50),(0xdab1d6d8560b80,25,25),(0x85688cf5b85e00,25,29),(0xcfbbb7e8bc65c0,25,47),(0xc281dd5f0cc840,25,48),(0x31394136e958f4a,25,49),(0x2e0a1a2a0367460,25,51),(0x29a843fe59ca7c,25,52),(0x8d59996ff95aac0,26,34),(0x1f65fdb0b6a1740,26,43),(0x590ff8da7bf840,26,50),(0x64ad92fb98fd50,26,52),(0x1917cb17924bf00,27,34),(0x1b4452338363ac0,28,34),(0x6046149ae6506e,28,49),(0x237a640f5192ec0,29,34),(0x3c9cf4172b76880,29,36),(0xbeb16c78559f4,29,39),(0xe9401d2f0764c,29,42),(0xee6c9430e34340,29,43),(0x99baa972a5b480,29,50),(0x23143f514dfa680,32,34),(0x99d9beaa18c680,32,52),(0x2aff98f7b23ff12,33,49),(0x1442b7146909944,33,52),(0x3164e838e6452c0,34,44),(0x2502f6fd8e15ff40,35,36),(0x5be05f7fb50b60,35,39),(0x1a20f0ccdc889300,35,43),(0x3d1c7184254ff00,35,46),(0x116e7796b57ee8a0,35,47),(0x15ca0b7bfb381a0,36,44),(0x184d635740271a40,36,48),(0x942247243bb06,38,49),(0x493e4f6d7cfb7,39,44),(0xd8dd3d5d7ec6f,39,52),(0x1bcd02716c7e40,40,48),(0x1d9d269125c561,41,49),(0x1525d46d9c4d99,42,44),(0x591206b70bf0080,43,47),(0x125dfaabbc13ce0,43,51),(0x2fbe039896c14b0,44,44),(0x2d1183d0c5f5930,44,48),(0x2a47e5ee5c10020,45,45),(0x6e71d4e543bf80,45,48),(0x29e98305b2788c2,46,49),(0x4bc4311cf6542a0,46,51),(0x7cb9186ce05fb27,47,49),(0x1aebc704a41fe20,47,50),(0x6ad776593cbcb80,47,51),(0x480a141347ad073,49,51),(0xf698e3ed138920,50,50),(0x7462bcb8300725c,51,52)]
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
theorem conclusion : AffineWireTree.Solves t13704 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13704

namespace W113Vega13.C00.N13706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x42d1c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13302012d020904]⟩,⟨2,0x2ff68,0x121101010001,[.raw 2 0x375ddfd 14 0x13402090401350133012b022308]⟩,⟨2,32433,0x120101010001,[.raw 2 0x37dddfd 14 0x1340201350133012b022302090a]⟩,⟨2,55751,0x120101011000,[.raw 2 0x37ddd7f 23 0x131020533052d052b1422021d021802160215020e0f13]⟩,⟨2,21891,0x110101021000,[.raw 2 0x35ddf7f 21 0x131020533052d0a22021d021a02190218020e0a11]⟩,⟨2,0x2294e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020133020904]⟩,⟨2,0x228fc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x21577,0x110210001110,[.raw 2 0x35f7f57 10 0x13502012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13706.length) := [(12428,0,0),(25698,0,1),(26339,0,2),(25423,0,3),(26438,0,4),(26381,0,5),(25712,0,6),(24854,0,7),(26925,0,8),(26511,0,9),(25273,0,10),(25927,0,11),(27099,0,12),(12328,1,1),(26243,1,2),(26994,1,3),(26736,1,4),(26654,1,5),(25677,1,6),(25953,1,7),(25980,1,8),(25304,1,9),(25538,1,10),(24408,1,11),(26878,1,12),(12904,2,2),(26039,2,3),(25711,2,4),(25791,2,5),(26140,2,6),(26414,2,7),(25709,2,8),(25919,2,9),(26277,2,10),(26155,2,11),(25481,2,12),(0x66ff1,2,18),(12326,3,3),(25593,3,4),(25679,3,5),(26059,3,6),(25144,3,7),(26681,3,8),(26976,3,9),(25901,3,10),(27406,3,11),(26022,3,12),(0x694b9,3,43),(12745,4,4),(25505,4,5),(26277,4,6),(26261,4,7),(25786,4,8),(26273,4,9),(26376,4,10),(26864,4,11),(25218,4,12),(12801,5,5),(26199,5,6),(26254,5,7),(25753,5,8),(26159,5,9),(26363,5,10),(26729,5,11),(25382,5,12),(12916,6,6),(25713,6,7),(26156,6,8),(25924,6,9),(25746,6,10),(25667,6,11),(26433,6,12),(12262,7,7),(26965,7,8),(26689,7,9),(25339,7,10),(26490,7,11),(27242,7,12),(0x361b9,7,50),(12583,8,8),(25410,8,9),(26502,8,10),(25764,8,11),(25211,8,12),(12609,9,9),(26082,9,10),(24955,9,11),(25809,9,12),(0x2c07b,9,18),(36016,9,25),(0x38078a,9,34),(12756,10,10),(25621,10,11),(26801,10,12),(11941,11,11),(26514,11,12),(0x23f80a,11,35),(0x5e231,11,43),(0xc2a82,11,48),(0x4109aa,11,51),(12142,12,12),(0x425fad,12,35),(0x3befc,13,50),(192,14,14),(28824,14,18),(0x35519,14,45),(0x431d0,15,49),(0x22738,15,50),(0x9886b,16,35),(25491,18,26),(0x3932b,18,29),(0x1aa863,18,35),(0x1ce54,18,43),(47951,18,49),(0x2d624,18,51),(0x4bac8,19,49),(63501,20,49),(20156,22,36),(24248,24,24),(39973,24,25),(51325,24,29),(0x753d5,24,34),(0x31af4,24,47),(0x887e8,24,49),(0x98b77,24,51),(73167,25,29),(0x243c4,25,34),(0x56449,25,47),(0x5577f,25,51),(0x2cd10,25,53),(0x46484,26,34),(4623,26,50),(0x276ff,28,49),(0x30d07,29,34),(0x67c7c,29,44),(0x2f815,29,49),(0x317fe,33,49),(0x8cdda,34,35),(0x1d4925,34,48),(0x8cc14,34,49),(0x5573d,34,50),(0x4e54c,34,53),(0xb1611,35,35),(0x5aa0df,35,36),(1807,35,39),(73733,35,42),(0x2a393,35,46),(0xb4a8b,35,51),(0xe1a8b,36,48),(0x121620,36,49),(0x6b145,36,50),(0x241485,36,51),(0x250948,36,53),(2430,39,45),(19947,39,48),(5574,39,51),(29276,39,53),(22882,40,43),(3409,40,50),(13658,40,51),(0xf0448,43,45),(43475,44,51),(0x6ae78,45,50),(0x12e3ed,47,49),(0x2aeb5,47,53),(0x23914,50,50),(0x6aab0,50,51),(0x25f70,50,52),(0x4fd4b,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1027,![25,-5,7,20,-3,-12,-8,-21,-29,-11,11,31,40]),(35677,![1,-3,2,1,-4,2,2,-2,1,2,1,0,-1]),(509,![26,-22,-6,40,5,4,1,37,-27,-31,10,-38,-17]),(53749,![4,-2,-1,1,3,-1,-1,0,1,4,-4,1,-2]),(32,![26,34,-12,-12,-24,-21,12,21,-16,6,21,33,-40])]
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
theorem conclusion : AffineWireTree.Solves t13706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13706

namespace W113Vega13.C00.N13708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3d0f5,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13302012d020904]⟩,⟨2,51238,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020904012d02]⟩,⟨2,83114,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13302012b020b04]⟩,⟨2,84370,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020133020904]⟩,⟨2,80244,0x120101011000,[.raw 2 0x37ddd7f 17 0x1310205361422021d02180415020e0f0d]⟩,⟨2,89179,0x110101021000,[.raw 2 0x35ddf7f 21 0x131020533052d0a22021d021a02190218020e0a11]⟩,⟨2,80924,0x1010010001211,[.raw 2 0x1df7f75 8 0x13602012c020904]⟩,⟨2,37387,0x1020010001111,[.raw 2 0x1ff7f55 14 0x136020131012c012b022202090a]⟩,⟨2,5706,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013302]⟩,⟨2,62149,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,54982,0x110110201110,[.raw 2 0x35d7f57 30 0x1932323119304b2d032701c822041e041d041a141804101e016e19013502]⟩,⟨2,0x1d71e,0x110112001110,[.raw 2 0x35d7f57 25 0x19322d311930462d03270221021e1418020d28016415013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13708.length) := [(5919,0,0),(11764,0,1),(11844,0,2),(12587,0,3),(11789,0,4),(11598,0,5),(11529,0,6),(12009,0,7),(10823,0,8),(11624,0,9),(12298,0,10),(12044,0,11),(12668,0,12),(5783,1,1),(12495,1,2),(11490,1,3),(11686,1,4),(12190,1,5),(12298,1,6),(11816,1,7),(12060,1,8),(11267,1,9),(11722,1,10),(11322,1,11),(11009,1,12),(0x7f619,1,24),(5059,1,39),(5781,2,2),(10816,2,3),(12275,2,4),(11818,2,5),(11910,2,6),(11039,2,7),(12912,2,8),(12390,2,9),(11018,2,10),(12404,2,11),(11564,2,12),(0x25e09,2,39),(6190,3,3),(11547,3,4),(11510,3,5),(11547,3,6),(0x9b631,3,7),(11852,3,8),(12788,3,9),(12285,3,10),(0x4f283,3,11),(12302,3,12),(0x10aa9f,3,24),(5944,4,4),(12170,4,5),(12000,4,6),(12126,4,7),(12067,4,8),(11541,4,9),(11685,4,10),(11021,4,11),(11101,4,12),(5908,5,5),(11824,5,6),(11635,5,7),(12058,5,8),(11825,5,9),(11530,5,10),(11975,5,11),(11862,5,12),(5920,6,6),(11613,6,7),(12037,6,8),(11797,6,9),(11519,6,10),(11966,6,11),(11860,6,12),(6137,7,7),(11937,7,8),(12247,7,9),(12023,7,10),(11541,7,11),(11885,7,12),(0x191f4,7,48),(41119,7,54),(5566,8,8),(10487,8,9),(11739,8,10),(11351,8,11),(11808,8,12),(5431,9,9),(12560,9,10),(0x211a2c,9,11),(12316,9,12),(0x732413,9,34),(0x23f5d1,9,36),(0x23b49,9,39),(6084,10,10),(12110,10,11),(12334,10,12),(6185,11,11),(12200,11,12),(0x1daaa,11,22),(0xa9a9ca,11,35),(1422,11,39),(0x8b44a,11,48),(0x26bcde,11,51),(0x35dc75,11,54),(5927,12,12),(0x7e33a,13,50),(0x3675c,14,50),(0x4c6fe,16,49),(0x51290,17,49),(0x3952c,18,49),(0x1935b,20,34),(0x50a52,20,49),(0x1ebb2,23,49),(0x1cc61,24,24),(31910,24,25),(0x11db10,24,34),(0x3e5e5,24,35),(5092,24,39),(0x30429,24,49),(51485,24,50),(0x4a14e,24,51),(0x5f072,24,54),(0x8557a,25,51),(0x25614,25,53),(0x79c11,26,34),(7642,26,39),(0x4e702,26,49),(0x4cf58,29,34),(6974,29,39),(13931,29,40),(0x2039d,29,44),(0x26f66,29,50),(96756,30,49),(0x432bd,31,48),(0x1247ae,32,34),(0x4147d,32,49),(0x3e2457,34,35),(87033,34,39),(0x6aa05,34,48),(0x320501,34,50),(0x16026d,34,51),(0x4f363,34,53),(0x7f3f12,35,36),(0x52b7e9,35,43),(50532,35,50),(0x102407,35,54),(0x1b8e6a,36,48),(6845,39,44),(93322,39,45),(832,39,49),(4056,40,48),(0xd7b17,44,50),(0x5f5d3,44,51),(0x37f9d,45,47),(0x37df3,48,48),(0xad8ff,48,52),(0xe49af,49,49),(0x97ea0,49,51),(0x6ebf4,50,51),(0x21199,50,52),(0x521d7,50,54),(0xb8ee9,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(319,![31,-38,12,-3,-34,17,17,7,22,6,8,-14,-40]),(319,![29,-24,-29,40,-20,-14,-14,12,-25,23,32,17,30]),(982,![6,-3,24,-5,-20,5,5,-34,-1,-3,-9,40,14]),(115,![17,13,-31,-18,8,-7,-7,-10,34,40,-14,14,-4])]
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
theorem conclusion : AffineWireTree.Solves t13708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13708

namespace W113Vega13.C00.N13709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x409583c4e7e74387f6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13302012d020904]⟩,⟨2,0xbbd6ff5ef2b03c138,0x1001100111200,[.raw 2 0x1f5f57f 8 0x133020904012d02]⟩,⟨2,0x1ba59ccd8c05498c36,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1360133012b020308012d02]⟩,⟨2,0xba226f655a6d84b38,0x101102111000,[.raw 2 0x375f57f 12 0x1360203040133012d012b06]⟩,⟨2,0x10ccbb918866a0e704,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13302012b020b04]⟩,⟨2,0x30f8e4c68d04aa34b0,0x110101021000,[.raw 2 0x35ddf7f 21 0x131020533052d0a22021d021a02190218020e0a11]⟩,⟨2,0x137b32ea53384cf734,0x111211000011,[.raw 2 0x3575ff5 12 0x1360130012b020b08013302]⟩,⟨2,0x2ab55eb3c711b2dd4a,0x101101210000,[.raw 2 0x375ddff 10 0x1360201300223020c06]⟩,⟨2,0xdd5b977fcd9b3154c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013302]⟩,⟨2,0x972d206f683c4281c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2f6cc3055e22dcfc0,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x9241ebcbc6217d60e,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401360133012b06]⟩,⟨2,0x3f4de751a68478050,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013602]⟩,⟨2,0xa3d42bda018ece956,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0xe1830344e8f93cd22,0x110110201110,[.raw 2 0x35d7f57 27 0xa36053214310f30192d01273c22041a041804100a012817013502]⟩,⟨2,0x1b95b96045a930728,0x110112001110,[.raw 2 0x35d7f57 25 0x19322d311930462d03270221021e1418020d28016415013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13709.length) := [(0x21b3c221363b83b164,1,16),(0x13f779528b108be12a,9,39),(0xa1e21f6cc0ee352fd6,11,50),(0x15811f4dad9e0ad152,13,43),(0x4ea36f94adcc971204,13,50),(0x34f8dfebaa8436a86c,15,49),(0x3ba69ec4fb1aff3fa6,15,50),(0x6911dcd3fe4866180,16,26),(0x6b7dbad18ba9b9b52c,16,34),(0x18f196b3cd8a5483328,16,35),(0x64fc5017b52049b08,16,48),(0x2eaa346c389ce4a504,16,49),(0xa19990dbc9003ec116,16,51),(0x25c2adbebc0ab1077c,18,51),(0x1da657418e8e9423c4,20,24),(0x526a2306f8be6e53c8,20,34),(0x9c3bc6462c056b5376,20,49),(0x20a231e95d7ceac0ec,22,24),(0x264b7a994d5d7399f4,22,43),(0x9fac6ddda95cd994a8,23,34),(0x4d5c90a7ac150e09cc,24,25),(0x873383dcc83043940,24,26),(0xd3f7d1f8387ce5e020,24,35),(0x1d58095a8063e49564,24,48),(0x3700ff519fd8b3a38e,24,50),(0xbb073779e9005b205e,24,51),(0x22d4532a2151a041dc,25,34),(0x3f0757648db5dc443a,25,43),(0x1261b6eb36bbe82f3a,25,54),(0x143cb5d13fb3ccae7d0,26,34),(0x711632ac1f9d7feebe,26,43),(0x2d26abd29bc883d91c,26,47),(0x3afc0a357f423157b2,26,49),(0x62c85905b1d054f7c0,26,50),(0x1b209dc6bc406047ea8,29,35),(0x14a16a5ba8f33dc11ec,29,36),(0x53656e8f8d2f9c9da,29,39),(0x590e913020c8048c,29,40),(0x2d95e116f83383ec58,29,43),(0x70040152e7def4b292,29,50),(0x43705146b1452699d0,31,34),(0xda3e77bbfac71360a,32,49),(0x1e8fe339c1876a82f4,33,34),(0xe19f4266892a9848,34,39),(0x9da273cae33ce498c0,34,46),(0x22af2b13a7cd6611828,35,36),(0x4fbe8477bf0f74b16,35,39),(0x13c16b79eac185d1326,35,43),(0x22bd141abc6c454bc4,35,46),(0x30c6cd84b6f4e0cf6ae,35,47),(0x735277d9dd1710a30e,36,45),(0xf67458ce3b0c82d528,36,48),(0x1228e7adb74c5263d0,39,45),(0x3f44cf4dca31b3e15,39,54),(0x74ba17363292468fc,40,48),(0xb5b79f3f9e826a77b,40,49),(0xb729f192a6e80c4f,40,51),(0x8617b60d0a88a5c0f,41,49),(0x5fad1392cbea409bb,42,48),(0x90e78d31c8482a47f5,44,50),(0xb4e1bbb95581260bcd,44,54),(0x4e93a74253ec1dafcc,46,49),(0xfc8d03825f44308dbb,47,49),(0x1c5123706e8e0cc11f1,48,48),(0x3b5f455e25eebe7213,48,52),(0x25a9ed12e24501db815,48,54),(0x6e9d33a5bc0e2013e5,49,49),(0xd1690b426ebf365883,49,51),(0x1c57165b7fb4b095c3,50,50),(0xbd58661dbc02e39786,50,51),(0x635d903a8b9e3bf0a,50,52),(0x3211ec4ace3aa98fe3,51,51),(0x6ade00e0fb651e326,52,53),(0x7f5fc7d64282010346,53,53),(0x13ea0480503da06801e,53,54),(0xca0e7529fe854eb5d7,54,54)]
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
theorem conclusion : AffineWireTree.Solves t13709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13709

namespace W113Vega13.C00.N13713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5f523dce26fc90f912a,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xcb2852ba8f94d90a6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1bc2f4364523682f650,0x110201011000,[.raw 2 0x35fdd7f 15 0x131020f360a23021a0618020e050b]⟩,⟨2,0xa9b1f0acb10c859ede,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1bb64d255902c136de2,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x6642059ff33dad232e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x1469db809cc7b97f42a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3c81f0547b6ed3eb08,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13713.length) := [(0x918208d80b96376bd0,10,39),(0x3dae923c2bd9d95401c,11,13),(0xad880f64b3f23d3f86c,11,26),(0x20f9c5e9efa2de9dbd0,11,29),(0x4338607c3fd6fbd95fc,11,33),(0x3302ea7585344ceace,12,39),(0x3cdfecf069758d14f8,13,14),(0x283b30c3e831a9c0aec,14,14),(0x62143770695ee60894,14,16),(0x46b3f509efa95005cc,14,23),(0x24a12f885c15eeb9cc,14,25),(0x12fc97a459d10ffd784,14,31),(0x84b06105b9a371e4e,14,39),(0x80a5eb4c58c1bbdb6,14,40),(0x21eb9458e735654ab92,14,43),(0x8cc8d36bd66d12538,15,35),(0x3521ed341450daa0a98,15,49),(0xe51657c4fe3b18abd0,15,53),(0xe42a3a67373ce7f6c,16,22),(0x19e932b98ff72b2afc,16,29),(0x46cc437091bee81a4,16,32),(0xb388255a4bb6c371a8,16,33),(0x134b8b65f10d43b700c,16,35),(0x2e7cac09698b77c540,16,52),(0x2a74a1ae387cb1bc6c4,17,44),(0x1dc02716d6bc73fe408,18,34),(0x1c5b231442da76da164,18,46),(0x3c1a663958af22ced04,19,35),(0x24b3e0536c115f3b07c,20,35),(0x6d8df31a7b5d28348,20,39),(0x1333b126b9c5527c854,20,49),(0x7cb11fcff736170cc8,20,53),(0x1ff2ed9daf9b081bfee,21,53),(0x28d91f5ce74ab141b98,21,54),(0x2a82e6bab90cfacf7a6,22,52),(0x143ac58df2eb46aa732,22,54),(0x4fbde27f66334d60a8,23,34),(0x5ea9eafa357e81c710,23,54),(0x12edd02e2f035ef8874,24,35),(0xc034e1302abe90c2d4,24,38),(0xc75102c2fae5186d8,24,39),(0x1cd3bfed59afb4ff7d4,24,44),(0x21dbbcc418c18e6e44c,24,49),(0xe830c8884f04d885ca,24,53),(0x901b267524fbf980a28,26,35),(0x22bb77050f4588c48e2,26,46),(0x2c84b4ae25725dbf816,26,49),(0x2e8036593cc05790c44,26,54),(0x49d096e06648adbc78,27,35),(0x635c93ebeccd311204,27,44),(0xa5d972a9362d042596,27,49),(0x2bd0a6fc329075bac84,28,35),(0x1653aafbe23919adda,28,44),(0x68d211c8e8494781cc,28,49),(0x1a7100ecb77bfa0c48,29,44),(0x112eca69f2ec9492fc6,29,45),(0x6d9b621af006bb5040,29,46),(0x418e53e374f761ce32c,29,50),(0x238c9fd3414ee4dc70c,29,53),(0x238fbc9803ede2f6e88,31,34),(0x8a2565f0b751ad9ee0,31,46),(0x67bedac5ce07ba5dbe,31,52),(0x16fe0184d43285bc13e,31,54),(0xc0cd411687385d767c,32,44),(0x11b359a62ae6db1568f8,33,35),(0x237b064a41871b7738a,33,49),(0x949981b9aa88df162e8,33,54),(0xc886a06dee659a3f74,34,39),(0x6969f2abc0bfaf22b4,34,40),(0x4ad68a89f09bbd837a,35,38),(0x88e60440caaa0e39f8,35,41),(0x7589d4f6922cfad546,35,42),(0x35f674a5645089ced9,38,49),(0x2b544e7ce7b76d0607,39,43),(0x10d970b56e7ee9b824,39,44),(0x1f47482e2678b08f76,39,46),(0x1a7012c39d44044506,40,46),(0x1ea9dd40787e196ce3,40,49),(0x4f174ee313871ff2ec,41,54),(0x8fab1b9c8e99dbd74f,42,49),(0x63ad5b1f3fc020b8d2,43,43),(0x224218df34dedf0cfef,44,53),(0x7c9ed3d26206fb2cf80,46,50),(0x21182d96224c30e1bef,46,51)]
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
theorem conclusion : AffineWireTree.Solves t13713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13713

namespace W113Vega13.C00.N13715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2423b,0x110101020011,[.raw 2 0x35ddff5 8 0x137020104013602]⟩,⟨2,0x404c1,0x110101020001,[.raw 2 0x35ddffd 8 0x137020136020104]⟩,⟨2,0x20ff2,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,26907,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,97344,0x111021000011,[.raw 2 0x357dff5 8 0x133020136022404]⟩,⟨2,0x21c4f,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x1c019,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,76175,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13715.length) := [(3363,0,0),(9725,0,1),(9335,0,2),(9234,0,3),(8361,0,4),(9508,0,5),(9978,0,6),(10165,0,7),(10217,0,8),(9772,0,9),(8331,0,10),(8878,0,11),(9287,0,12),(3952,1,1),(8970,1,2),(8887,1,3),(9814,1,4),(9905,1,5),(8183,1,6),(9152,1,7),(8713,1,8),(8980,1,9),(9169,1,10),(8893,1,11),(8170,1,12),(79903,1,16),(64794,1,44),(0x266053,1,50),(0x152b71,1,53),(3896,2,2),(8863,2,3),(10094,2,4),(8865,2,5),(8529,2,6),(10090,2,7),(8589,2,8),(9352,2,9),(8677,2,10),(10015,2,11),(9441,2,12),(0x27206c,2,53),(4472,3,3),(9669,3,4),(9194,3,5),(8908,3,6),(9337,3,7),(9118,3,8),(9119,3,9),(8820,3,10),(8964,3,11),(8860,3,12),(3728,4,4),(9274,4,5),(9831,4,6),(8792,4,7),(9528,4,8),(9278,4,9),(9984,4,10),(9349,4,11),(9682,4,12),(4154,5,5),(9536,5,6),(9076,5,7),(9064,5,8),(9147,5,9),(9100,5,10),(9505,5,11),(9899,5,12),(4089,6,6),(9291,6,7),(8409,6,8),(9038,6,9),(9309,6,10),(9550,6,11),(8627,6,12),(3960,7,7),(9076,7,8),(8710,7,9),(9903,7,10),(8593,7,11),(8980,7,12),(4182,8,8),(8980,8,9),(9618,8,10),(9884,8,11),(9221,8,12),(4463,9,9),(9346,9,10),(8914,9,11),(8968,9,12),(3974,10,10),(8654,10,11),(8893,10,12),(3824,11,11),(0x940db,11,12),(0xc4241,11,50),(0xe4198,11,54),(3990,12,12),(2365,12,13),(0x3023c,12,14),(0x7ed39,12,50),(0x1d1b82,12,51),(0xb4e8b,12,54),(371,14,14),(0x2f6ac,14,43),(0x629d6,14,45),(53892,14,50),(27591,16,20),(0x19a74,16,22),(24777,16,29),(0x6437c,16,43),(0x33196,16,48),(0x2b292,16,52),(0x25947,17,44),(0x28a63,17,50),(73263,20,53),(47334,21,49),(0x2f5c3,22,35),(0x47ed1,22,36),(0x4658a,22,53),(0x20419,24,24),(88136,24,44),(0x1c226,28,49),(0x67294,29,35),(0xfd7ca,29,36),(6649,29,39),(0x3b4a1,29,45),(0x5081e,29,49),(0x68495,29,50),(0x6fd97,29,53),(0x27574,30,49),(0x3cd17,33,35),(0x3cc5a,33,45),(0x63f25,33,49),(67085,33,50),(0x1760f1,34,35),(0x1bf8fd,34,36),(85209,34,39),(0x2aa05a,34,44),(0xb130e,34,45),(0x13d554,34,49),(0x205906,34,50),(0x38c54,34,52),(0xcc985,34,54),(0x84802,35,35),(0xfff49,35,48),(0xe66d0,35,50),(0x162118,35,52),(0x14b32a,35,53),(0x11840e,35,55),(0x2a1fa0,36,49),(4,39,39),(60066,39,44),(7756,41,49),(27507,42,49),(0xfa7e0,43,53),(82255,44,44),(71274,44,50),(0x347c9,44,52),(0x1c176,45,45),(0x187e1,46,50),(0x24209,48,49),(0x82cb5,49,53),(0xe9abd,49,55),(0x2abece,50,54),(0x38ee8,52,52),(0x10e6e6,53,54),(0x93756,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(405,![24,-1,37,9,-23,4,7,-40,1,-13,29,-17,-7]),(28746,![1,0,-3,-4,-2,0,1,2,2,-3,3,-3,1]),(654,![32,-2,-19,5,-3,-9,-18,-1,-29,-2,26,40,20]),(917,![7,-40,-3,-7,12,30,-30,4,-11,-3,3,-7,-33]),(45512,![4,2,0,-4,2,-2,4,-1,-3,0,-2,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t13715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13715

namespace W113Vega13.C00.N13716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6bcb43324fa0773dc2,0x110101012001,[.raw 2 0x35dddfd 10 0x131012f012d06013702]⟩,⟨2,0xa93f3a95d74b7f000e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013302]⟩,⟨2,0x16ed8e01a31da9ec10,0x110101012000,[.raw 2 0x35dddff 10 0x131020137012f012d06]⟩,⟨2,0x39c6a38ae26590744a,0x110102011000,[.raw 2 0x35dfd7f 29 0x1310214370a350a34052d0a2c0a2b0221021f061902180415040e2319]⟩,⟨2,0x6f3b3e900d2621cce0,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x8097818bd16c48c82c,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x60a7e63bb8acb81b6,0x110101210001,[.raw 2 0x35dddfd 29 0xa352334323105301e2d2d2c322b012814236e220a1d02194619013702]⟩,⟨2,0x2bf3ed695094192840,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b020a370a36053505340a320a31142c0a230420041f02112817]⟩,⟨2,0x5a7489aca61979c4d4,0x111021000011,[.raw 2 0x357dff5 8 0x133020136022404]⟩,⟨2,0x41449eea0776359936,0x1001102111000,[.raw 2 0x1f5f57f 14 0x1370131012f012c012b0a012d02]⟩,⟨2,0x21e71be61da591fbe0,0x1001010201110,[.raw 2 0x1f77f57 29 0x137020a352334323105301e2d2d2c322b012814236e220a1d02194619]⟩,⟨2,0x10c30935982d58ca28,0x110121000011,[.raw 2 0x35ddff5 8 0x133022404013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13716.length) := [(0xfb26c0e992e232a2fc,13,46),(0x1b3d325037dbd4b9f10,13,50),(0x6ca771c0b9bcee3a38,14,14),(0x63702823e96bfd3ddc,14,22),(0xa160e397740a2d6954,14,43),(0x6ca3d5514993e51492,14,45),(0xf9383e44fe17c31a20,14,53),(0x90c449ea497bb5dec2,15,50),(0x303cb43a64b02eb808,15,52),(0x11e5a83d0f879a7269c,15,55),(0xfe4597cc696597cf8,16,22),(0x291caa08bbc9e7b800,16,33),(0x833d5c6586b2fd5e6,16,52),(0x16782542c657abdff6,16,55),(0x6ac2169a05f94eb7a4,17,34),(0x9d0ed4765c7a3b92a0,17,55),(0x8c9ef963182d7fd5b4,19,44),(0xbf578dedbc204d184e,19,52),(0x44330a352849a8defa,19,54),(0xd71159eab9adefe838,20,36),(0x5fb360e24c3e331cc0,20,44),(0x1b59588492bf02efb64,20,55),(0x3aae0a68298fa95038,21,36),(0x12d286b1d2d9e5a6c3e,21,53),(0x909d4ff2dff90324d4,23,34),(0x2fe641e0127f253f68,24,24),(0x68506cf2382416c0a0,24,25),(0x28fa18fd976e1e3d0b0,24,36),(0xc4238cfbd26f609f5c,24,44),(0x6f989674eb3ac539a4,24,47),(0x272192bb54e515cf7c,24,55),(0x319b802ef69efe9c08,25,29),(0x1df5a550e5b263abe,25,44),(0x4000d7be9105ca1bf34,26,34),(0x36ace5f629eb2b90a6,26,44),(0xe7636feac1f8087482,26,49),(0x14b68bf6452d37b2f6a,26,50),(0xe2f409b66f843e19a4,27,49),(0x1f2822bd1b7cd09bc6e,28,49),(0x12d6370b01a4716f38c,28,52),(0x74f3dcc42a563d75e,28,53),(0x79101db2f78f7b8ab4,29,35),(0x41a402422cdd600a980,29,36),(0x12396336b7cfc063b00,29,44),(0x30e1b66e963082dc3e,29,45),(0x41bdb587b5251074dc,29,46),(0x99d244ac73e42d662a,29,50),(0x2b596b9f0f2aa5ea042,29,53),(0x3c34553a215b63a01b0,29,55),(0x8ab073c2afe5a3567c,30,34),(0x87a6fe98c87f5cf09a,30,44),(0x9cc6e9606ea104df40,30,52),(0x50f2b6d8d04a687d04,31,34),(0x3745e848670ce566f24,32,36),(0x13910f74f9eb69b87a,32,52),(0x8f2a09ebfdc0e528c0,32,53),(0x48a0ea637f7a61a45a,33,44),(0x16cf7d2d26d827283fa,33,49),(0x63a5c8a19775bb6fe,33,52),(0x5cb69615f1d4fe148,34,38),(0x3648f32f1601f85a80,34,39),(0x389b4f34cb0a074f7c,34,40),(0x314fcf8c6cbfa846c6,35,42),(0x81548bd6f3b9f85c3,39,49),(0x33b22301f1fdeccff,40,49),(0x1c042cf698b903456d,41,49),(0x866abf3908d6788fc,41,52),(0x122af7de3f777ac384,42,43),(0x1216a79d08bf33cbb7,42,45),(0x19ff35e53ea8529e85,42,48),(0x1442fc83ddc19f73bd,42,49),(0xb4c4a3ef97f743ee09,43,43),(0x75f8bef6c7299da9d5,44,50),(0x324ab30f5ca497f924,45,48),(0x2c55fd4c8fe3bf6d214,45,53),(0x155daaba09514c0a85b,48,48),(0x22020c50c9250005d6,50,52),(0x97827518f8e7ad715d,50,54),(0x1514ac85c29ce10cb01,52,52),(0x1b2b109efde0bb0b1ff,53,54)]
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
theorem conclusion : AffineWireTree.Solves t13716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13716

namespace W113Vega13.C00.N13721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x113e4fcbf8cef13b2f2,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x1a5ad4c7212664719fc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013302]⟩,⟨2,0x1ac2750731ac40823a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013802]⟩,⟨2,0x1990840a994b193085e,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0xdb1127e6128e6769bc,0x1001102111000,[.raw 2 0x1f5f57f 14 0x1390131012f012c012b0a012d02]⟩,⟨2,0x52421b6c8c2aca8b36,0x1001010102110,[.raw 2 0x1f777d7 10 0x1390201340133013106]⟩,⟨2,0x3d7bcf1941e23894cc,0x110102011000,[.raw 2 0x35dfd7f 14 0x13102013901340133012c012b0a]⟩,⟨2,0x18d48f71fd379557252,0x110101012000,[.raw 2 0x35dddff 10 0x1310201390134013306]⟩,⟨2,0x510c9c13dccefbc26,0x110101012001,[.raw 2 0x35dddfd 10 0x1340133013106013902]⟩,⟨2,0x496878e4f938182a14,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0xed8832f7c9e3fafdb4,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0xeb472d7262928513ec,0x110010001112,[.raw 2 0x35f7f57 10 0x13702012f012c012b06]⟩,⟨2,0x1b8161d02be3405a5f6,0x110010002111,[.raw 2 0x35f7fd5 14 0x1370201390131012f012c012b0a]⟩,⟨2,0x93c7eddf5ea11a71d6,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d0201390131012f012c012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13721.length) := [(0xbb9dba68010b5db4ec,2,39),(0x4bfe6c3dc879a45feb2,14,55),(0x692fbc20aca1afe4a34,14,57),(0x12573ecfda983aaf398,18,29),(0x8bc31068a081b27dcc,18,53),(0x2a2d7cb93891c119d20,20,34),(0x1c1abddd00c85325b78,21,36),(0x2b552ed4dd5fef4ccba,21,49),(0xf7a9fc1e37d46229bdc,22,34),(0x3c2b91d20576487fed8,22,54),(0x389d6d4f07d21875c5e,22,57),(0x78b9d72b52e4d28c890,23,34),(0x325d04475f7bd2d234c,23,49),(0x11584363c823067410,24,24),(0x22cc2acac0f26e01288,24,25),(0x60a188e675ec4a41398,24,36),(0x115143257b73d0af9b2,24,44),(0x3f64db81662402d3cd8,24,48),(0x24132faf107e7f84732,24,49),(0x1514434f37f99f91fc8,24,50),(0x60efa6ad42322e965cc,24,51),(0x6baeb2011d160194d7a,24,57),(0xcb906139d688ec7660,25,25),(0x8d381c84cf7f596964,25,34),(0x1d5f569dcd0d07d7f80,25,36),(0x2786c0be68cce774424,25,47),(0x1fd91a100c7016c52f0,26,34),(0xc034328451beb101f0,26,36),(0x1c9a20241d3d63a2914,26,49),(0x2ee50a0b22d3577a398,27,44),(0x25aa040bb96830e3478,28,49),(0x505e4558a61d89e48b0,29,35),(0x3fedeb8baedd7892b68,29,36),(0x18d0cf83c307cb28c0,29,42),(0x3b6214516ff6b910c8e,29,44),(0x7123e45734a352e4b74,29,50),(0xcad365d54aba11616b2,29,51),(0x5ec56b8f93ef2c54dd4,29,54),(0x40ad89e9359c403ba6,29,56),(0x741bfaba0bcb80503a6,29,57),(0x953eaec10ba9f88fee8,32,36),(0x18386bea58f2049bece,32,49),(0x3bed97d61995f1c21f4,32,57),(0x81a6ee33029455ffd58,33,34),(0x131de3e8d7484040b200,34,48),(0x11ecd14c4ce2a5b3f9a2,34,50),(0x10284d700581ee3ce450,34,57),(0xb0659a853ce629017c,35,42),(0x1dff4a5fbeadad02b58,35,54),(0x17dc2049e8eb684695d4,36,44),(0x14c64f9818973e43d086,36,52),(0x5f067f0131625c30360,36,53),(0x6a4d6433fd8ad3171a,38,49),(0x2c0e589b83e02789a8,39,44),(0x17000b6a071a0602f9,39,52),(0x123b9ebe8a09cf39fe,39,53),(0xa2bb9c4291cc38c6803,43,43),(0x26243d65301e233ec48,43,45),(0x1a758545d96ba38eb28,43,54),(0xb60eb7909d916425cb,44,44),(0x7e9430c6aabb6774f95,44,51),(0x5e482e7d863235ae237,47,47),(0x9c7f85109be071939a,47,55),(0xba924b427bb257cf04d,47,56),(0x857aa112e070fe7cfca,48,48),(0x14c11fd5c190da51e2f6,48,51),(0x438ba69c65bfdd341e2,48,54),(0xc6fac1648b5d0fb67da,50,53),(0xdbea8d1fab5e02c49e4,50,55),(0x124436890db1271e55c7,51,52),(0xaed792da3360947b09,51,53),(0x49956fe1aedc38b0d2b,52,54),(0x339f8ea8c14ed574c8,53,57),(0x72bc7914ab462837dda,54,57),(0x67699ccf5df3ef2dd6,55,55),(0x1616a860d5209aa65fc,55,57),(0xba1e970ef129a058f8b,56,56),(0x3054dc84177000d2790,56,57)]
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
theorem conclusion : AffineWireTree.Solves t13721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13721

namespace W113Vega13.C00.N13723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,46503,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013302]⟩,⟨2,0x2e689,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x2ba80,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013802]⟩,⟨2,0x482aa,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x468e6,0x110010001112,[.raw 2 0x35f7f57 10 0x13702012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13723.length) := [(9402,0,0),(18778,0,1),(18441,0,2),(18226,0,3),(18642,0,4),(19085,0,5),(18799,0,6),(18278,0,7),(18960,0,8),(18092,0,9),(18637,0,10),(18402,0,11),(19265,0,12),(9453,1,1),(18916,1,2),(19275,1,3),(18320,1,4),(18676,1,5),(18035,1,6),(19069,1,7),(18192,1,8),(17712,1,9),(19171,1,10),(18194,1,11),(19566,1,12),(9759,2,2),(20446,2,3),(18085,2,4),(18392,2,5),(17085,2,6),(20501,2,7),(17342,2,8),(17462,2,9),(19691,2,10),(17499,2,11),(19467,2,12),(0xd108f,2,50),(9667,3,3),(16860,3,4),(18922,3,5),(17700,3,6),(20049,3,7),(18329,3,8),(18909,3,9),(19110,3,10),(18250,3,11),(18269,3,12),(0x1835fb,3,34),(9567,4,4),(18984,4,5),(20248,4,6),(17078,4,7),(20057,4,8),(20375,4,9),(17455,4,10),(19844,4,11),(17323,4,12),(9270,5,5),(18359,5,6),(18470,5,7),(18324,5,8),(17757,5,9),(18894,5,10),(18427,5,11),(19524,5,12),(9982,6,6),(17385,6,7),(19300,6,8),(19405,6,9),(17989,6,10),(19431,6,11),(18020,6,12),(10057,7,7),(17791,7,8),(18917,7,9),(19186,7,10),(18562,7,11),(18636,7,12),(9388,8,8),(18517,8,9),(18399,8,10),(18944,8,11),(18866,8,12),(10081,9,9),(18227,9,10),(19220,9,11),(17012,9,12),(9538,10,10),(18417,10,11),(19187,10,12),(9350,11,11),(17755,11,12),(0xef9b1,11,58),(9966,12,12),(0x1b584a,12,44),(0x1f1e8,14,49),(0x9286c,17,34),(43427,18,29),(86768,18,53),(0x1d01f,20,34),(0x3792c,21,36),(76,22,36),(9014,22,39),(0x86bcd,22,51),(0x63f17,23,34),(32994,24,24),(0xabd2d,24,34),(0xde6b7,24,36),(11272,24,39),(0xf3dfe,24,43),(0x5ff46,24,48),(0x75de5,24,49),(0x9797d,24,50),(0x5dabb,24,55),(0x5078e,25,57),(0x1d4e5,26,34),(23381,26,49),(0xc4c14,29,35),(0x1e940e,29,36),(31656,29,39),(0xa3b13,29,50),(0x85494,29,51),(0x190bc,32,34),(2780,34,38),(0x4b7ef,34,49),(0x619ec,34,50),(0x2a01c8,34,52),(66013,34,53),(0x75f55,34,58),(0x57e86d,35,36),(59862,35,39),(0x2b396f,35,43),(0x38fa8,35,48),(0xfa97f,35,49),(0x2bd5d,35,54),(0x16e7ad,35,55),(0x7720f,35,58),(0xeb449,36,43),(0x1e0543,36,52),(47664,39,44),(6758,39,48),(55557,39,52),(27164,39,53),(15000,39,58),(0x14ae6b,43,43),(0x1f4a0,43,44),(21102,44,47),(70374,44,50),(0x8cffc,47,49),(0x5af43,47,54),(0x960da,47,55),(0x151a5e,48,51),(0x8ce9e,48,54),(0x19f20,48,55),(0x3ba75,49,52),(0xb937e,49,53),(0x61253,49,55),(0xc5782,49,56),(0x14661c,49,57),(0xb785e,50,53),(0x58692,50,56),(0xb642e,50,57),(0x19c60,51,52),(0x1ae88,51,53),(0x11a258,52,55),(0x1e8ad,53,55),(0x13d0f0,54,58),(0x94d92,55,55),(0x1ea0d5,55,58),(28100,56,56),(33996,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1349,![12,-6,15,20,-3,-18,-7,-28,-15,12,-9,40,26]),(1311,![22,11,-11,-24,-2,17,4,-30,13,-40,2,-10,38]),(29886,![0,2,3,-3,-4,2,1,-1,2,2,-1,1,-1]),(337,![0,15,30,-25,-40,18,7,-11,22,20,-9,12,-14]),(35233,![4,-1,-1,-2,-2,-2,0,1,0,0,3,0,-1]),(1482,![2,-17,-39,-29,40,-6,36,-33,20,26,-21,21,-24])]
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
theorem conclusion : AffineWireTree.Solves t13723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13723

namespace W113Vega13.C00.N13724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1b713,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013302]⟩,⟨2,85308,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013802]⟩,⟨2,94714,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x4674b,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,29982,0x110101021000,[.raw 2 0x35ddf7f 10 0x13102013a0202020106]⟩,⟨2,0x29cab,0x110020001111,[.raw 2 0x35fff55 25 0x13702143a0f31142c142b01271424041d06190a1802172815]⟩,⟨2,12506,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,38989,0x1001010120001,[.raw 2 0x1f777fd 10 0x13a0201310202020106]⟩,⟨2,63384,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,91522,0x110010001112,[.raw 2 0x35f7f57 10 0x13702012f012c012b06]⟩,⟨2,11426,0x110101021110,[.raw 2 0x35ddf57 10 0x1310202020106013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13724.length) := [(6433,0,0),(13364,0,1),(13247,0,2),(13119,0,3),(13602,0,4),(12859,0,5),(13856,0,6),(14075,0,7),(13767,0,8),(13846,0,9),(13052,0,10),(12899,0,11),(13277,0,12),(6725,1,1),(13677,1,2),(13253,1,3),(13284,1,4),(12881,1,5),(13564,1,6),(13683,1,7),(13753,1,8),(13736,1,9),(13266,1,10),(13333,1,11),(13103,1,12),(0x39746,1,57),(0x128da6,1,58),(6950,2,2),(12444,2,3),(13269,2,4),(12171,2,5),(14261,2,6),(14208,2,7),(14466,2,8),(13586,2,9),(13171,2,10),(12660,2,11),(13040,2,12),(0x27227,2,39),(6430,3,3),(14195,3,4),(13820,3,5),(13884,3,6),(13562,3,7),(12902,3,8),(12876,3,9),(13199,3,10),(12568,3,11),(14122,3,12),(0x370ecd,3,34),(6552,4,4),(14485,4,5),(12536,4,6),(12607,4,7),(12809,4,8),(13058,4,9),(13826,4,10),(14103,4,11),(13455,4,12),(6988,5,5),(13423,5,6),(13581,5,7),(12234,5,8),(13796,5,9),(12819,5,10),(13124,5,11),(14093,5,12),(6379,6,6),(12897,6,7),(13679,6,8),(13448,6,9),(13826,6,10),(14261,6,11),(12895,6,12),(6194,7,7),(13444,7,8),(12736,7,9),(13885,7,10),(14430,7,11),(13556,7,12),(7140,8,8),(13503,8,9),(13415,8,10),(13652,8,11),(13106,8,12),(6040,9,9),(13962,9,10),(13367,9,11),(13834,9,12),(6454,10,10),(13105,10,11),(13507,10,12),(5946,11,11),(13334,11,12),(6359,12,12),(24641,14,49),(0x3c23b,15,49),(0xc26f6,17,34),(0x1b3c2,18,29),(0x3632c,19,44),(0x98f12,20,36),(7862,20,39),(0x3106e,20,51),(38148,20,54),(0x26d75,20,58),(81656,21,36),(177,21,39),(0x8363e,22,36),(30208,22,39),(5320,23,29),(17735,24,43),(25996,24,47),(0x425c7,24,49),(0x7049d,24,50),(58884,25,43),(79857,25,58),(62647,28,49),(394,29,31),(0xd81c9,29,35),(0x73a3b,29,36),(25326,29,39),(0x320f1,29,43),(0x438a7,29,44),(0x94c38,29,48),(0x24e17,29,49),(0xf3c02,29,50),(0x42ad7,29,51),(0x1add5,32,49),(0x94e99,34,44),(0x5ed25,34,48),(0x65990,34,50),(0x8c6e3,34,52),(0x51e960,35,36),(0x349a6,35,58),(0x6a589,36,44),(0x825a5,36,48),(0x1a0cc2,36,52),(91912,36,53),(9901,39,44),(37114,39,48),(38316,39,52),(24659,39,53),(1050,42,48),(0x9b0a9,43,43),(0xad107,43,44),(0x11583d,43,58),(70513,44,47),(0x26fc6,47,49),(0x47bb2,47,53),(0xa013a,47,55),(0x14bec1,47,58),(0x20b21,48,51),(0x3ffa4,48,54),(0x1803de,48,58),(0x3df8d,49,52),(0x71424,49,53),(0x2f215,49,55),(0x5159f,49,57),(0x315d1,49,58),(0xa5f6e,50,53),(0xaa0be,50,54),(0xc5adc,50,56),(0x31e31,50,57),(5882,53,58),(0x13d9b9,55,55),(16994,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42404,![0,1,1,1,1,-2,-1,-2,-2,0,0,3,4]),(18,![23,12,35,8,-40,8,-22,-18,23,-15,28,20,-29]),(1354,![13,2,15,14,-10,2,-15,-32,-15,-6,2,40,21]),(1045,![5,9,-3,-25,0,8,13,-11,3,-40,10,-13,22]),(544,![14,15,40,-13,-32,-26,2,1,39,-4,13,6,-25])]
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
theorem conclusion : AffineWireTree.Solves t13724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13724

namespace W113Vega13.C00.N13725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x75d1bb1c51647b0b8,0x11021000011,[.raw 2 0x3d7dff5 23 0x138020a37052e052c14240a23021908180a0c1e0b1413]⟩,⟨2,0x3e27ca452f5028acc,0x11012000011,[.raw 2 0x3d77ff5 36 0x1380201a0363c3501a03401b932322e552c032702f2230a190618041766110e1003d11b]⟩,⟨2,0x10fbd8e7f81349f770,0x120101011000,[.raw 2 0x37ddd7f 23 0x131020a3805350a343222021d021806150214080e2313]⟩,⟨2,0x18419c2bc4dca0c04,0x1100102111100,[.raw 2 0x17df55f 36 0x1a0363c3501a03401b932322e552c032702f2230a190618041766110e1003d11b013802]⟩,⟨2,0x295b7e1b6aba37bcc,0x1100120111100,[.raw 2 0x17df55f 23 0xa37052e052c14240a23021908180a0c1e0b1413013802]⟩,⟨2,0x207affa515d827d04,0x1120100111100,[.raw 2 0x17df55f 23 0x5350a340f31052e052c282202140211060e1413013802]⟩,⟨2,0x120671be81058e5f4,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0xd56da7c6f59c8f12c,0x110010001112,[.raw 2 0x35f7f57 10 0x13702012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13725.length) := [(0x26d6acd7a7065f3f28,1,35),(0x7a6bbc693495817f38,1,54),(0x2670e934570c0c11c,2,39),(0x687c4c7fbcfd217d0,11,20),(0x206e60f7b6f3788e08,11,29),(0x178b0659ba4273fc4,11,49),(0x66aada5003b6abbea4,11,52),(0x5de0ef96a04299956,11,53),(0x2eae5d46796c9ad10,12,25),(0x83c2a875b0bc17d8c,12,47),(0x1c6161fd811fb778c,14,39),(0x13bbcacb7a8273a598,15,49),(0x3a3943fef43112ba8,16,24),(0xea8340e887d3fa1d4,16,44),(0x16040c82f61ff33a2c,16,52),(0x9952748d3527da83c,17,34),(0x5b476d9ccb04cbf6c,17,50),(0x2614a48e0483e72b98,17,55),(0x57242499a93259050,18,29),(0x2215b412bcc663390,19,34),(0x8f69f9ef9e3cb3110,19,35),(0x7939289f3204502c,19,44),(0x3270a2ae37d62e250,19,47),(0x5b0fc81d56acef5a1c,20,34),(0x94d35ee59841d35c,20,39),(0xb36d41c08e750d1c,20,51),(0x5eb0c1d46febd5150,20,54),(0x13c9d3e1c2162a937c,20,55),(0x1fb2752618ba58236c,21,36),(0x172d9c3eeebdbd38d4,23,34),(0xc0540d9dc31eb99f0,24,24),(0x47bf35a48f365c370,24,29),(0x2f7204979f845708,24,39),(0xc60ffd3a3dfc68f7c,24,49),(0x2878ae16a1eb01eae4,24,50),(0x487ce74db9d9c0584,24,55),(0x10d604733367f194bc,24,56),(0x3f80050ae39b15dc8,25,29),(0x6de07b67760e84ebc,25,34),(0xb153d904f9d156b18,25,36),(0x52914f6a2d37b29d8,25,46),(0x276e1da65981d6680,25,53),(0x24123f9e253630b0,29,34),(0x161617e27b9e4f2ca8,29,35),(0xd16f8648c751d614,29,39),(0x11ab8082c1c4d1b58c,29,44),(0x42309f72ebbecc2e30,29,50),(0x1413409fc905655bb4,29,54),(0x1dddf102f288168cc,32,34),(0x2a9e7508199dadc44,32,50),(0x228968f7c8c532c20c,34,46),(0x36a9047f1327702c2,34,47),(0xff57405548ed0325a,34,49),(0x9a25d752acd917e592,34,50),(0x4c70b0bf71a9bf0480,34,52),(0x34a0375b1865ba8724,35,36),(0x732c0b35bbcf1cbf4,35,44),(0xc2fad44a625b3fb84,35,52),(0x13b8505d3fb437fdc6,36,43),(0x2fced3405866a4a06c,36,44),(0x270c14c6d46161abcc,36,46),(0x10d6e4c015867923fe,36,47),(0xd48aacc57c5add72ca,36,56),(0x18238c6c1947a93d0,39,44),(0xbf8a6ca76cf3c238,39,53),(0x562f722e3461398,42,44),(0x2551d00292bd54814,42,56),(0x31d4332b40318ae46,43,47),(0xdd7b7fc167a386c18,44,44),(0x138ff6d299f4d0386,46,49),(0x1a08ab5dee5a025eb2,47,54),(0x1a484570a57540109a,48,55),(0x145412276fc2a7594e,49,49),(0x17654d53db3f7412a0,49,53),(0x9e2c85529b4025412,49,54),(0x179243452fc10a0334,49,55),(0x19f90b0fc32413ba86,50,52),(0x33a822b3c486b54477,50,53),(0xc1bcaa19335443638,51,52),(0x3cfab9c7abeb3570c8,52,54),(0xb934e2eb9e39d865f,53,54),(0x3ed18614daa3d419c,53,55),(0x602376f88f20416e9e,55,55),(0x41c66aadbb7e092748,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13725

namespace W113Vega13.C00.N13730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x15eafb134fa04111980,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x1e09cc1b2a8ce8cf948,0x111021000011,[.raw 2 0x357dff5 8 0x133020138020c04]⟩,⟨2,0xef642b4aa5cf412d54,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020c04013302]⟩,⟨2,0x6ac22002242a2ef9bc,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x21113310857e541fdc8,0x120101011000,[.raw 2 0x37ddd7f 21 0x13102053b0534052b1422021d02180215040e0f11]⟩,⟨2,0xeee717783fed04ccac,0x1010010201110,[.raw 2 0x1df7f57 12 0x13b020c040133012f012c06]⟩,⟨2,0x6e36156f55af23f198,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x5223e2d6aa19e6262c,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013702]⟩,⟨2,0x1148694f9b798c088d8,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013702]⟩,⟨2,0x68ecf8ac0ab46a8e8c,0x101101210001,[.raw 2 0x375ddfd 12 0x133012f012c06013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13730.length) := [(0x86ab57ac0c09ab39638,11,52),(0x4edd89ec3ab6f854dbc,11,57),(0x184ffa6d7574d1a117c,13,50),(0x305e827c8a2df3fe14,14,39),(0x3dcddf0877b78fa7e0c,14,50),(0x57997a24619ae49ec8,16,34),(0xc5353e1d131ac29740,16,35),(0x43fed84ce7ae2fa1a0e,16,52),(0x17ce0d2b702c0624b60,16,53),(0x39f4c63c68755336594,16,59),(0xd884d47363fb30090,17,17),(0x9705c5757cba0efa74,17,57),(0x2e8b3c0e71241316740,18,34),(0x82b54f11d1abc50240,18,49),(0x8ec03e97a5ecdd8e28,20,59),(0x8b79738ae7b92526330,22,34),(0x239a79349a7ee9331e4,24,49),(0x2602faf5fe732896894,24,50),(0x244a1e182389db9f4d4,24,52),(0x1730f977323b2803504,24,53),(0x34e40ffad4d3a0714c8,24,55),(0x4ae7a17528d8a3d4ad4,24,59),(0x76b02b6c135f06d160,25,36),(0x2510e14c24ba70758ac,25,47),(0x57058620c82e8973cc,25,49),(0x4388ffc658beeff9288,29,35),(0xb89a5ca88bed8c5c90,29,36),(0x246f6330df7a60a4498,29,44),(0x8381fb52fa82a79b67c,29,50),(0x74f8a123dca4d1a9e68,29,54),(0x75904d7aeec525a8664,29,59),(0x3f467ab815bb8ec9f0,34,39),(0x80ad0b0734d89ce425c,34,46),(0x23663b20bca8de5e36d8,34,50),(0x25d6bc0205f9f980ddc,34,57),(0x855373fd224e75d593c,34,59),(0x1053bb198a3b5f3ad380,35,49),(0x17688e116796c8fe138,35,57),(0xbc5f168b1da084431c,36,43),(0x47ab8126371e7e3e094,36,45),(0x562fcd1622b795cf2c8,36,48),(0x1288e90b99e7c266980,36,56),(0x21426277702f405cea,39,44),(0x47d1e726c285166a1,39,52),(0x834ca9646e49c5a9a,39,53),(0xa454d0b47954f3e66,40,47),(0x25476b7c4b22c0f54,40,52),(0x132b29e8c3b54eb5d3,41,52),(0x225e02d5247b5d18a,41,59),(0x2bfc5031358332035a4,43,48),(0x36cf8c53b9920ab6936,44,44),(0x4b30919405d26d5fa0a,44,50),(0x275d43697aaa228174,45,45),(0x10a8ded89c3f62147a4,45,48),(0xd3c7fac4d3d549cd87c,45,51),(0x1e7c344b5f497e50ab4,47,47),(0x6e80033f7866862beee,47,49),(0x62bdd54856a262e4aea,47,56),(0x1f026ef8e25449edbe4,48,51),(0x3d441b2f9886027746,48,54),(0x75a7e45d31964624762,48,56),(0x8d4594df111779b21c2,49,49),(0x7facb7e9f1d03438044,49,50),(0x615a9ad7a1083bd4cca,49,56),(0xebdec80d563a99d4f60,49,57),(0xd3bb037496df8eda14,49,58),(0x2513942675a443aff28,50,52),(0x58e0456143793f9edfa,50,53),(0x8736d35e2d0471d43ae,50,55),(0x32fa65ba2c610201ab3,51,52),(0x303566e788558cb15b2,52,54),(0x7ba56b17fd4beee179,52,55),(0x3217617813509c56798,53,53),(0x615e6ad3ccf979f2a6,53,55),(0x84649e7f1ff9bbbd02,53,59),(0xab302e96481f7605ca2,54,59),(0x6056fbeb211310c6bf0,55,55),(0x4d339b2432078d3ab54,55,59),(0x3ab011f131754e9c940,56,56),(0x1e0701c487a3eda9f8e,57,57),(0x1879063176bfc532ec8,58,58),(0x49138a5ba9b1d2b4f08,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13730

namespace W113Vega13.C00.N13733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2f2f5,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,18277,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x427d9,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x2644c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390138013706013302]⟩,⟨2,0x23d9c,0x111021000011,[.raw 2 0x357dff5 10 0x1330201390138013706]⟩,⟨2,1314,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,16261,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13702013902]⟩,⟨2,79375,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x1af62,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013702]⟩,⟨2,5132,0x1101101010002,[.raw 2 0x175ddff 8 0x13b020130022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13733.length) := [(1292,0,0),(2577,0,1),(2998,0,2),(2705,0,3),(2745,0,4),(2802,0,5),(2751,0,6),(2812,0,7),(2899,0,8),(2844,0,9),(2416,0,10),(2635,0,11),(2235,0,12),(1249,1,1),(2579,1,2),(3130,1,3),(2650,1,4),(2749,1,5),(2788,1,6),(3025,1,7),(2972,1,8),(2985,1,9),(2429,1,10),(2290,1,11),(2506,1,12),(975,2,2),(3423,2,3),(2811,2,4),(2546,2,5),(2599,2,6),(2776,2,7),(2631,2,8),(2654,2,9),(2834,2,10),(2125,2,11),(3633,2,12),(35186,2,39),(0xa9bdc,2,50),(484,3,3),(2412,3,4),(2937,3,5),(2982,3,6),(2229,3,7),(2492,3,8),(2513,3,9),(3017,3,10),(3918,3,11),(1654,3,12),(0xba4ae2,3,34),(1311,4,4),(2833,4,5),(2824,4,6),(2759,4,7),(2764,4,8),(2745,4,9),(2631,4,10),(2786,4,11),(2280,4,12),(1272,5,5),(2571,5,6),(2628,5,7),(2539,5,8),(2606,5,9),(2806,5,10),(2641,5,11),(3175,5,12),(1271,6,6),(2597,6,7),(2542,6,8),(2567,6,9),(2853,6,10),(2676,6,11),(3252,6,12),(1121,7,7),(2293,7,8),(2324,7,9),(3162,7,10),(3291,7,11),(3213,7,12),(1151,8,8),(2353,8,9),(3145,8,10),(3132,8,11),(3374,8,12),(1165,9,9),(3148,9,10),(3065,9,11),(3385,9,12),(1100,10,10),(2265,10,11),(1997,10,12),(776,11,11),(2988,11,12),(0x47db5,11,48),(105,12,12),(98083,12,49),(0x1e3cb,15,49),(0x19388a,16,35),(0x49597,16,48),(25116,17,49),(48580,24,47),(0x6ae27,24,49),(0x1f7ac,24,50),(0x1dbe2,24,52),(0xaa94a,24,61),(0x487ea,25,47),(9426,25,48),(0x2ecc1,25,49),(7112,25,55),(27366,25,61),(39573,26,49),(0xfb8bc,29,35),(0x170256,29,36),(13049,29,39),(0x9b649,29,50),(0x1315fe,34,35),(0xda0de,34,36),(0xa654d,34,43),(79511,34,48),(0x4b8a9,34,50),(0x338dff,34,52),(0xfd8ea,34,56),(25467,34,57),(0x27080,34,61),(35958,35,39),(0xc7b25,35,50),(0x3ff83,35,51),(0x101815,35,53),(0x1bf983,35,55),(0x24ca58,35,59),(53287,36,43),(0x1097a5,36,47),(0x2f680,36,53),(0x191d4,36,55),(0x136e63,36,61),(3731,39,44),(5016,39,52),(7091,39,53),(8506,39,58),(11587,39,60),(25468,39,61),(0x7eaf8,43,44),(0x9ceeb,44,50),(0x1cc7b,44,51),(0xc4a91,46,49),(93169,47,55),(0x230dd,47,56),(0x8dad8,48,51),(0xfa47a,48,54),(0x8e1cc,48,56),(0x1d2ce,49,50),(74662,49,52),(0xbcf9e,49,53),(74939,49,54),(57306,49,57),(0x18ad5b,49,58),(0x5b8b3,50,52),(0xde200,50,53),(60536,50,55),(0x3fe6b,50,59),(0x5ece7,50,60),(0x3146d,54,61),(0x813c0,55,55),(0x21944,56,56),(0x2c61d,56,61),(0x564ab,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(771,![0,6,20,-15,-28,6,0,-21,8,8,10,40,-3]),(1117,![1,-2,2,32,8,-15,-17,-9,-15,8,-2,19,40]),(781,![10,-13,-37,40,0,-2,0,15,6,6,-3,-36,28]),(182,![11,12,-9,-6,4,-6,-8,-20,-19,-20,23,15,40]),(1204,![4,4,8,-40,-15,11,12,-6,0,2,6,28,-31]),(54425,![1,3,-2,2,-2,-1,-1,-2,-3,1,3,4,3])]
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
theorem conclusion : AffineWireTree.Solves t13733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13733

namespace W113Vega13.C00.N13734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4dfbcdf,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013702]⟩,⟨2,0x56902c7,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x15ad4912,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x60b27ab,0x111021000011,[.raw 2 0x357dff5 10 0x1330201390138013706]⟩,⟨2,0x899a8c8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390138013706013302]⟩,⟨2,0x951dd21,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x15d0b0f,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x25108a4,0x1101101010002,[.raw 2 0x175ddff 8 0x13b020130022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13734.length) := [(0x891c6,0,0),(0x112b81,0,1),(0x112c33,0,2),(0x112d13,0,3),(0x112560,0,4),(0x112968,0,5),(0x112889,0,6),(0x112b27,0,7),(0x112b3a,0,8),(0x112966,0,9),(0x1129f4,0,10),(0x1128d3,0,11),(0x1129db,0,12),(0x894eb,1,1),(0x112a3a,1,2),(0x11275c,1,3),(0x1128a1,1,4),(0x1127c8,1,5),(0x112914,1,6),(0x11288c,1,7),(0x11286c,1,8),(0x1128f9,1,9),(0x11291d,1,10),(0x112a02,1,11),(0x1127ae,1,12),(0x3ef38739,1,61),(0x88fc7,2,2),(0x112aa8,2,3),(0x11294d,2,4),(0x11291c,2,5),(0x1128aa,2,6),(0x112760,2,7),(0x112715,2,8),(0x112c60,2,9),(0x112ab7,2,10),(0x112784,2,11),(0x112e88,2,12),(0x32bfe7,2,39),(0x8912d,3,3),(0x11269d,3,4),(0x11277c,3,5),(0x112cd6,3,6),(0x1127f0,3,7),(0x112579,3,8),(0x1128f6,3,9),(0x112a1f,3,10),(0x112fc8,3,11),(0x1126bc,3,12),(0xb9d728,3,16),(0x2760a0448,3,34),(0x8923a,4,4),(0x112ad1,4,5),(0x112d23,4,6),(0x112939,4,7),(0x112944,4,8),(0x112ad1,4,9),(0x112a76,4,10),(0x112cb3,4,11),(0x112957,4,12),(0x69db6ea0,4,50),(0x894e3,5,5),(0x112921,5,6),(0x1128a2,5,7),(0x112996,5,8),(0x112872,5,9),(0x1127f3,5,10),(0x11280c,5,11),(0x1127d4,5,12),(0x892be,6,6),(0x112980,6,7),(0x112a90,6,8),(0x112776,6,9),(0x112785,6,10),(0x112440,6,11),(0x112974,6,12),(0x89456,7,7),(0x1127a7,7,8),(0x1129e8,7,9),(0x1128b7,7,10),(0x112a0c,7,11),(0x112936,7,12),(0x89434,8,8),(0x1128f3,8,9),(0x112957,8,10),(0x1129d9,8,11),(0x112939,8,12),(0x892a8,9,9),(0x1128f6,9,10),(0x11285c,9,11),(0x1126b2,9,12),(0x226089b5,9,36),(0x893f9,10,10),(0x112813,10,11),(0x11280f,10,12),(0x891f1,11,11),(0x112b0a,11,12),(0x892e2,12,12),(0x2d8c3f6,15,50),(0x5950a5a1,16,35),(0x11054ae5,16,48),(0xf1d8a6d,16,52),(0xc3047c9,22,36),(0x3acecd9,24,35),(0x27485c3,24,48),(0xbc8e8f8,24,49),(0xce50b44,24,50),(0xfc09a76,24,52),(0x363fb77d,29,35),(0x47c50cdb,29,36),(0x14db18e,29,39),(0xbfd48ab,29,44),(0x177df290,29,50),(0x763d1b,32,50),(0x5925ab,33,39),(0x1b9d5ee8,34,35),(0x441d1f8,34,39),(0x1723eb1e,34,45),(0x32ece4a7,34,49),(0x30ad1840,34,50),(0xb43ab065,34,52),(0x231c02c,34,53),(0x70a1d95,34,54),(0x4e8356d8,34,56),(0x31e9a39f,35,49),(0x68c0783b,35,55),(0x6e3fc9ad,35,59),(0x692a72ed,35,61),(0x3c79600,36,43),(0x214035bc,36,47),(0x601f8557,36,48),(0x1131f0b7,36,53),(0x500266e4,36,55),(0xb8dc2,39,39),(0x2149217,39,44),(0xe229c5,39,48),(0x2832922,39,53),(0x129c611,39,57),(0xcc7110,39,58),(0x2641ca07,44,48),(0x146b6ea4,44,49),(0x263ed0c1,44,50),(0x11633a1b,44,61),(0x4d82f99,47,50),(0x14904e8f,47,55),(0xf18b90,48,53),(0x3d4207c,48,54),(0x77f44a54,48,61),(0x1796d5ad,49,49),(0x59457c6b,49,53),(0x2abf771e,49,56),(0xda66a41,49,57),(0x2a922dcd,49,58),(0x4a5cf301,49,59),(0x17b3f44e,49,61),(0x16f4acaa,50,52),(0x335342ac,50,53),(0x13c5d6c9,50,58),(0x9fb0b4e,50,59),(0x30541c7b,50,60),(0x257e83bd,52,53),(0x9a0a4a1,52,61),(0x2b971b46,53,56),(0x1160d6d4,55,55),(0x1a1b3272,55,56),(0x7d7f79,55,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x47ecf,![18,8,-14,-40,-20,5,21,-16,-26,-14,25,38,12]),(0x375d3,![3,10,20,-40,-14,7,16,-10,6,-7,9,9,-27]),(0x18c88,![10,5,7,1,-19,-33,3,-24,-13,17,26,40,35]),(0xf2306,![8,40,30,19,-23,-13,-20,23,11,-15,0,-10,0]),(0xb8806,![8,-8,33,-40,-15,-11,21,-12,-6,4,4,38,-19]),(0x55e84,![19,8,-33,5,-8,-25,-3,-4,-34,6,40,24,26]),(0x15ab2e,![9,-2,3,-40,-15,10,24,0,-5,-8,7,15,-26]),(0xee4fe,![9,-8,-40,-6,-6,4,15,-15,-7,32,0,9,24]),(0x13b0fd,![18,17,-1,17,-13,-29,-13,10,-40,-1,34,26,-3])]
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
theorem conclusion : AffineWireTree.Solves t13734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13734

namespace W113Vega13.C00.N13735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x24a11b8d3b9e86e54b8,0x1001102111000,[.raw 2 0x1f5f57f 15 0x13c01370131012f0206020b012d02]⟩,⟨2,0x12ade744edb54a94684,0x1001120111000,[.raw 2 0x1f5f57f 16 0x13c013b01380131012b02220c012d02]⟩,⟨2,0xa1f0ba1f85069678f6,0x1201100111000,[.raw 2 0x1f5f57f 12 0x13c013b0131022208012d02]⟩,⟨2,0x2c2d027d5df07663da,0x100102111100,[.raw 2 0x37df55f 15 0x13c013a0131012c0206020b012b02]⟩,⟨2,0x1b8b159d21fb7702abe,0x1000120111100,[.raw 2 0x1fdf55f 29 0xf3c053b053923380f3605350f340f2e0a241422061904183c19013302]⟩,⟨2,0xeb50d284a3f911ca6e,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x2437e8863890a3d9f6,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0xa44dffb1d8ad24adf2,0x1001010102110,[.raw 2 0x1f777d7 10 0x13c0201340133013106]⟩,⟨2,0x7fbb65254776d0647e,0x1001010201110,[.raw 2 0x1f77f57 16 0x13c02013401330131012c012b02220c]⟩,⟨2,0x47c976f5281e1d9f90,0x110102011000,[.raw 2 0x35dfd7f 14 0x13102013c01340133012c012b0a]⟩,⟨2,0x358a9d05a5771962864,0x110101012000,[.raw 2 0x35dddff 10 0x13102013c013a012b06]⟩,⟨2,0x34e5242491fea437cc,0x110101210001,[.raw 2 0x35dddfd 16 0x13401330131012c012b02220c013c02]⟩,⟨2,0x166e72a2d87d3980024,0x210101011000,[.raw 2 0x3dddd7f 12 0x13102013c013b012d022208]⟩,⟨2,0x917197617dba1ce104,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0xc388d6db527bffcd06,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0xf7ad92db50db0d139a,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013702]⟩,⟨2,0xeffaec87b071eeb5ce,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013702]⟩,⟨2,0x105fc9e4e3d9fb41994,0x111021000011,[.raw 2 0x357dff5 29 0x133020f3c053b053923380f3605350f340f2e0a241422061904183c19]⟩,⟨2,0x1f60eb4cba4203af74,0x1101101010002,[.raw 2 0x175ddff 8 0x13b020130022304]⟩,⟨2,0xb92941b1e8e7c31c42,0x10110201110,[.raw 2 0x3dd7f57 18 0x13c01310130012c012b02220c013b022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13735.length) := [(0x1356a549624e9b9e30,13,35),(0x11c45490b762b20280,13,50),(0x234fa51e5e66edc10c8,14,49),(0xd449c7268f1bcecf78,15,49),(0x360717681b7976b4a42,15,60),(0x318da25b98b92fbec38,16,35),(0x5a0cadd9e08d0d5ad3e,16,52),(0x3d5b7be108599737f52,17,44),(0x7408a5242208f037bc,17,59),(0x108e7a5bb0a9f7380a60,18,34),(0x49773ef440e306afee2,18,49),(0x9a9335e2a46b46f950,18,53),(0x40c90abfbe7002acda0,19,35),(0x6756ba7c6b9f58f4094,20,34),(0x1359c2461194e6d03a2,21,60),(0x87afd6d7f57411e46cc,22,34),(0x2c0adba22f86c93995c,22,36),(0x46280ec24d56f2ae3aa,22,54),(0xf1c5fe58b4824547e88,24,35),(0x63fc2544c6a1916f158,24,36),(0x28d4013704b86b2998e,24,50),(0x18cb922bc008b03df98,24,52),(0x86ecc5385dba7a4502,24,55),(0x421d0dd6bd294b47390,24,60),(0x48570a5e305371148aa,25,47),(0x242b633893d1093c9c0,25,56),(0x3a789e7fcba816778a2,25,59),(0x1c2b743d92a6cc91c7c0,26,34),(0xa68b12ff1e4935feb42,26,59),(0x35fe638d27b14873a64,28,34),(0x18bcea8826b07b7f2c0,29,35),(0x19a3db7964ea0ce0fc00,29,36),(0x67dce8b9d6aa8c25e00,29,44),(0x1151ad8bb76d6f318b4,29,50),(0x3e80038b865fae156f8,29,51),(0xc2db14c1662296bc0aa,29,60),(0xb92cf9a5f4ffa5f3c44,31,34),(0xbec7306a05953a1057c,32,36),(0x219dc94fd11e4548820,33,34),(0x3b25cffbf55c68ce9f0,33,49),(0x1a721b56402070c2f8c,33,54),(0x677de3ff2cdee487e2,34,39),(0x5aa1c641e79e928486,35,39),(0x88119f8e290c814550,36,48),(0x2f49e31eb8fc0db30f0,36,53),(0x12c99dac3bcc51c47dfc,36,56),(0x4607b3a11cfa7fd6c5,38,49),(0x80e8ec723957212e3c,38,60),(0x1ee218cc0498b54e47,39,44),(0x1288fa871acad7da276,40,49),(0x7ed0e11f5b699a6608,40,52),(0x1f0f81829e8dda888b,41,60),(0x59601e0d247c5ddf24,42,48),(0x5575c9c13a3e6c9324,42,49),(0x4f44d4005b58e3b18a0,44,44),(0x3fe94321ca436fe677a,44,50),(0x495c3febf67be08ea1b,45,45),(0x1439d29556f1fd289267,45,51),(0x38040bb44368c6c41da,48,51),(0x1a2b492f28cc5498aa6,48,54),(0xd42c7952fdf08b42904,48,56),(0xb1acd97158557f1bc84,49,52),(0x13dcef9b10fbe09fbbcd,50,53),(0x71d432bf29352d589d5,50,58),(0x2a8aec2591db1fed861,52,56),(0xf306aa4866bca78545,53,54),(0x680668da29f93416667,53,56),(0x1972d0d94cefb7e6f206,53,60),(0x64e78cf0d91bc68e249,55,55),(0x7ce31583e18c8fd38ff,56,56),(0x5c980dca7e0f5ba92bc,57,57),(0x3a15dc0dee60fcfb8bc,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13735

namespace W113Vega13.C00.N13736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x20989,0x111021000011,[.raw 2 0x357dff5 25 0x13302053a0a390a380534052e052c14240a23021908181e15]⟩,⟨2,0x27e70,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,37662,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x48a4a,0x120101011000,[.raw 2 0x37ddd7f 21 0x13102053a053805341422021d02160215040e0f11]⟩,⟨2,65292,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13a0138012f020b08012d02]⟩,⟨2,29300,0x120101011001,[.raw 2 0x37ddd7d 14 0x131012f012d06013a0222020206]⟩,⟨2,45700,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53a0a390a380534052e052c14240a23021908181e15013302]⟩,⟨2,5994,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x36170,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13736.length) := [(15899,0,0),(28608,0,1),(28411,0,2),(28385,0,3),(28464,0,4),(30005,0,5),(30009,0,6),(29062,0,7),(29426,0,8),(28869,0,9),(30453,0,10),(29891,0,11),(29753,0,12),(0x14c044,0,58),(15227,1,1),(30530,1,2),(29836,1,3),(29160,1,4),(29204,1,5),(29175,1,6),(29101,1,7),(30160,1,8),(30255,1,9),(29011,1,10),(29775,1,11),(30186,1,12),(15242,2,2),(29469,2,3),(29172,2,4),(29458,2,5),(29468,2,6),(28907,2,7),(30254,2,8),(30486,2,9),(28717,2,10),(29878,2,11),(30214,2,12),(14880,3,3),(30568,3,4),(29616,3,5),(29607,3,6),(28662,3,7),(28564,3,8),(29952,3,9),(29203,3,10),(30678,3,11),(29959,3,12),(0xb59973,3,34),(15543,4,4),(29223,4,5),(29254,4,6),(29991,4,7),(28566,4,8),(29289,4,9),(29311,4,10),(28987,4,11),(29176,4,12),(14646,5,5),(29360,5,6),(30269,5,7),(29763,5,8),(29021,5,9),(29775,5,10),(28717,5,11),(28894,5,12),(14657,6,6),(30269,6,7),(29794,6,8),(29035,6,9),(29738,6,10),(28681,6,11),(28944,6,12),(14940,7,7),(29639,7,8),(29645,7,9),(28706,7,10),(28685,7,11),(28701,7,12),(15168,8,8),(29765,8,9),(29196,8,10),(29850,8,11),(28624,8,12),(14838,9,9),(29545,9,10),(29897,9,11),(29276,9,12),(0xa2d67,9,44),(14927,10,10),(29902,10,11),(30641,10,12),(14806,11,11),(31826,11,12),(0x61b52,11,22),(0x1ba514,11,35),(0x16114d,11,52),(14914,12,12),(0x4f2a1,13,50),(0x18c45,17,57),(0x18857,18,29),(94557,22,34),(3319,22,54),(0x733a3,24,49),(0xa3e20,24,50),(0x7e86a,24,52),(0x25d6d,24,53),(0x198e9,25,47),(43938,25,58),(23289,26,36),(0x4585c,26,58),(21693,29,31),(0xecb82,29,35),(0xcb859,29,36),(0xad2a4,29,50),(0x20096,29,51),(0x4716e,29,54),(0x2afb8,29,56),(0x5dce4,31,34),(0x3a5ff,34,34),(0x1bd0b9,34,35),(35919,34,39),(0x24ee49,34,47),(0x33b9e9,34,48),(0x18294a,34,50),(0x213994,34,52),(0xac459,34,56),(0x1643e4,34,57),(0x37da41,35,36),(0x22a356,35,47),(0x2a453,35,49),(0x2aa617,35,54),(0xcd667,35,58),(0xdea6d,36,48),(23469,39,44),(35677,39,53),(44832,42,58),(26029,43,50),(0x347fa,44,44),(0x7f5ee,44,47),(0x1adde5,44,48),(60856,44,49),(0x31665,44,55),(81359,45,48),(0xc7575,45,50),(0xe1f24,47,56),(0x11a661,47,58),(0x14480c,48,51),(0x10bda8,48,54),(0x97302,48,58),(0xadfbd,49,49),(0x167e0d,49,50),(0x3ac4a,49,52),(0x9153f,49,53),(0x213e2,49,56),(0x11e4d7,49,57),(0x232429,50,52),(8388,50,54),(39228,50,56),(0xb0225,50,58),(0x24054,51,52),(0xda529,52,56),(0x1a458,52,58),(80536,53,57),(0x1151c7,55,56),(0x40f61,56,56),(0x129a5e,56,58),(0x290d9,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1971,![4,-3,-4,-3,0,2,2,2,0,-2,1,-3,-3]),(159,![40,-35,-36,-27,-4,18,18,21,-1,-23,8,-30,-29]),(547,![8,18,24,-26,-40,5,5,3,40,10,-10,-4,-11]),(975,![40,-4,-6,-2,-24,-5,-5,-24,-5,-6,27,29,32]),(2917,![5,9,20,11,-6,-16,-16,20,-12,-22,25,21,-40]),(3787,![12,-6,6,32,-9,-22,-22,17,18,-6,7,-40,21])]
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
theorem conclusion : AffineWireTree.Solves t13736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13736

namespace W113Vega13.C00.N13737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9a675f3,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x12a3c74,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020304012d020c04]⟩,⟨2,0x21b1d01,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x89f8297,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013902]⟩,⟨2,0x1b8a8e1,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4e61b61,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020c04013302]⟩,⟨2,0xdcfc4a9,0x120101011000,[.raw 2 0x37ddd7f 27 0x131020539053505340530052b3222021d021802160615080e2317]⟩,⟨2,0x3af248e,0x1101210000,[.raw 2 0x3f5ddff 12 0x1390201300223020c020b08]⟩,⟨2,0x36a4474,0x100120111100,[.raw 2 0x37df55f 8 0x138020b04012b02]⟩,⟨2,0x2d2ec7,0x1110010201111,[.raw 2 0x15f7f55 12 0x1300223020c020b08013902]⟩,⟨2,0x1b0c6ba,0x1010010201111,[.raw 2 0x1df7f55 12 0x1300223020c060139020b04]⟩,⟨2,0x8a99091,0x111021000011,[.raw 2 0x357dff5 8 0x133020138020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13737.length) := [(0x8ed68,0,0),(0x11daea,0,1),(0x11db17,0,2),(0x11d7fb,0,3),(0x11d93a,0,4),(0x11da51,0,5),(0x11db8d,0,6),(0x11da7c,0,7),(0x11db62,0,8),(0x11daaf,0,9),(0x11da28,0,10),(0x11da69,0,11),(0x11d8c3,0,12),(0x8ed26,1,1),(0x11d9d6,1,2),(0x11db4b,1,3),(0x11dac4,1,4),(0x11d9f5,1,5),(0x11da73,1,6),(0x11daee,1,7),(0x11da90,1,8),(0x11da39,1,9),(0x11da10,1,10),(0x11d88d,1,11),(0x11db41,1,12),(0x8ebf0,2,2),(0x11dc63,2,3),(0x11dbbb,2,4),(0x11da3f,2,5),(0x11da06,2,6),(0x11dad6,2,7),(0x11d999,2,8),(0x11da47,2,9),(0x11da6a,2,10),(0x11d7f1,2,11),(0x11dc71,2,12),(0xa4c9791,2,16),(0x8ebd8,3,3),(0x11d8fd,3,4),(0x11dc44,3,5),(0x11db0e,3,6),(0x11d81b,3,7),(0x11d9f0,3,8),(0x11dbdb,3,9),(0x11da49,3,10),(0x11e10a,3,11),(0x11d886,3,12),(0x12e325bc,3,16),(0x27348a714,3,34),(0x8ecad,4,4),(0x11db77,4,5),(0x11da8b,4,6),(0x11d956,4,7),(0x11d9ed,4,8),(0x11db1e,4,9),(0x11da82,4,10),(0x11de01,4,11),(0x11d97b,4,12),(0x8ed4a,5,5),(0x11d9be,5,6),(0x11d9ef,5,7),(0x11d945,5,8),(0x11da72,5,9),(0x11d9c3,5,10),(0x11dad0,5,11),(0x11dc4a,5,12),(0x8ecea,6,6),(0x11db91,6,7),(0x11db1e,6,8),(0x11d93d,6,9),(0x11dab9,6,10),(0x11d7ce,6,11),(0x11da78,6,12),(0x8ed57,7,7),(0x11db83,7,8),(0x11dacc,7,9),(0x11da8c,7,10),(0x11da19,7,11),(0x11d87b,7,12),(0x8ed79,8,8),(0x11da8d,8,9),(0x11daa0,8,10),(0x11d76c,8,11),(0x11da14,8,12),(0x8ecb8,9,9),(0x11da5f,9,10),(0x11d9a9,9,11),(0x11db57,9,12),(0x8ed7d,10,10),(0x11d9d9,10,11),(0x11d97b,10,12),(0x8eca3,11,11),(0x11e028,11,12),(0x2082492,11,39),(0x78e9c425,11,48),(0x3bd9abe3,11,49),(0x3b89e20b,11,50),(0xd23ee81,11,53),(0x8ed0e,12,12),(0x9297f4a,13,50),(0xfd240e,16,26),(0x281e0b00,16,35),(0x84bf617,16,48),(0x22cc7c11,16,52),(0x4296e68,16,53),(0x1a40ca57,22,36),(0x25b917aa,24,34),(0xd68ce6a,24,35),(0x3a203d,24,39),(0x8c1082b,24,49),(0x1e6e149b,24,50),(0x1eabcc96,24,52),(0x18b9f820,24,53),(0x69ce4c02,29,35),(0x37302779,29,36),(2837,29,39),(0x10b9067,29,45),(0x1570722,29,48),(0xa2283af,29,49),(0x2f803123,29,50),(0x8d4d448,29,56),(0xcf30cc5a,34,36),(0x319611d3,34,43),(0x254dec26,34,48),(0x1a32cfbe,34,49),(0x34fdbde,34,50),(0xf792b8f,34,52),(0xabb290e,34,54),(0x4a546bde,34,56),(0x5d23c595,34,57),(0x6720c15f,35,36),(0x52a35196,35,47),(0x14e073bf,36,43),(0x215a0a4f,36,47),(0x19343fb0,36,50),(0x1e61abc1,36,51),(0x2d2b9ae8,36,53),(0x629ed56e,36,57),(0x1fbf636,39,53),(0xc073f3,39,57),(0x3d015ac5,44,49),(0xea201b4,45,48),(0xb8e9000,47,57),(0x12c7144a,48,48),(0xda8d4f6,48,49),(0x26b66d0,48,51),(0x53c2e3,48,53),(0x349523de,48,54),(0x1820a475,49,49),(0x1f3e46ee,49,50),(0xe253970,49,52),(0xd2fa6a6,49,53),(0x1bab907d,49,56),(0x40de89de,50,52),(0x29fe0e10,50,53),(0x20c54201,50,54),(0xe1d0fac,50,56),(0x1f249b9,51,52),(0x15d6b17c,51,53),(0x12f614b4,52,57),(0xc85eed8,53,54),(0x9a1f764,53,56),(0x28d916dd,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa3bd0,![11,-3,-40,15,11,2,-6,9,-6,-6,8,-28,21]),(0x825fc73,![1,1,0,-3,-2,-2,2,2,2,0,1,-4,-3]),(0x1a70f,![15,7,-2,-31,-17,-16,17,18,23,-3,7,-40,-30]),(0x79bd3,![28,22,6,-25,-14,17,4,1,6,-2,-37,2,40]),(0xcdfe0,![9,5,17,8,-1,9,-35,11,16,-40,9,0,-4]),(0x2d786a,![9,-12,-11,40,20,-10,-12,8,-9,-8,-3,-34,27]),(0x1ff06,![22,-28,-17,-20,24,-14,-12,-4,-18,-26,40,12,-20])]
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
theorem conclusion : AffineWireTree.Solves t13737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13737

namespace W113Vega13.C00.N13739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8d711567614af66ff5936b64,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x9235c3891faacd4517809fe,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x97683e99db077c460890b98,0x1000100111102,[.raw 2 0x1fdf55f 6 0x13402013302]⟩,⟨2,0x142add77f3d9b101a113a352,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1b8de07f6d2d6190cb06912,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x927bfd4c22b666686164fc6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7c957172832f489d152099c,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x8a9e71848bc66e5c81c354c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0xc80c28bb158f0a5fe34c252,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0xd0f36223221d1213b43a4e0,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0x3b7e98de1a86795bf8c72be,0x111011000012,[.raw 2 0x3575ff7 6 0x13302013402]⟩,⟨2,0x8ee0014f9fbd5ff2dd305a0,0x1001210100111,[.raw 2 0x1f777d5 15 0xf390a23021a0618020e050b013102]⟩,⟨2,0x1e0e0ccc1bcc78e941262092,0x110201011000,[.raw 2 0x35fdd7f 15 0x131020f390a23021a0618020e050b]⟩,⟨2,0x7d1097ae723395b143c3024,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13739.length) := [(0xee31ec8f77fa85ad3af897c,11,26),(0x48521dd11fe8dc000eb4baa0,11,33),(0x1a6d4ff80050c6baee91efd4,13,14),(0x19894c21fa69a98d8d1be6f6,13,50),(0x1df400ca8d40b418aece603c,14,14),(0xb05b2cccd71362a2632f780,14,16),(0x90e37602c952946d3eb2f22,14,53),(0x21e56e42a8ce2670ffa2ba50,15,50),(0x1768ee79a429cb14cd2642c,16,22),(0x8ea65ad5532f74104ae0ba8,16,26),(0x1c606c77c3007485a3bd079c,16,52),(0x1e3d08ffa7279eb5bf94bfe2,16,53),(0x31b4559099148bf836f657aa,17,44),(0x10ca8f50f1613c14a3dbdb32,18,46),(0xb0b3dbcd3a11b432add3b9c,18,52),(0xa9f262a15646d30d1c966f6,18,53),(0x2a3028308f2178c54573fbd6,18,56),(0x4c4c5e51fc7bd9fadf4f6710,19,35),(0x166e0d98d378cd2c345850b2,19,56),(0x547da445ef4c46304ff0268,21,54),(0xf60a10840ed3224fd0538ea,22,54),(0xe673a02eb8e3199fd3d44d4,23,34),(0x80849d2256f561543462a52,23,49),(0xd82f51ffd11f9eca9aea1d4,24,25),(0xf764bc7fc672339edd5b6ce,24,38),(0x17241ec9aaf0a41fcde6226,24,39),(0x83e3c7e903a59bc1883304,24,40),(0x6c343bf75b0b97f277c77c48,24,44),(0xc38ce18897feb7dcfe57a00,25,29),(0x138e366312865e08b61e3084,25,47),(0x3bb70abcbf94fa8918b3caa4,25,56),(0x5e8bb19bb31c92763a6b7bc4,26,35),(0x48e0d68fba0f98f3363bb066,26,45),(0x5635fb6d8674243ea11ec898,26,49),(0x8966b0f442f7bf2ca1776fca,26,56),(0x1c2bf8782a94a2f7f139662a,27,45),(0x9c5de50b4c912ffd3eb3d60,27,51),(0x30a49ef26faa39823f197c1c,27,54),(0x873993774394d92170d718,29,39),(0x16d2c63c6c62e201434489fa,29,45),(0x3f933713055dce013cedd150,29,50),(0x13beb4d5af46ecb8f82388c2,29,54),(0x96b2a1c49bd4964366fdee8,29,57),(0x119b1930e56bc8c9ab009b34,31,53),(0x14c886a45a012a2d3e769e60,31,56),(0x15511011ad7e774744e58a8,32,39),(0x1d331899f958f856b414dc908,33,35),(0x1f295db37991aec92ab07b4,33,45),(0x45931e3d2b7be6730841eece,33,49),(0x57aace776d5f5640e07f882,33,50),(0x379090795b84f979c353ce4,33,56),(0x125a2d1df502ac0fe70de65c8,33,57),(0x11f6fa44c3e7a0deb90ad8e6,34,39),(0x11e3a7ea531f8bf993f83c3a,34,40),(0xd202061bbedeb6cd9cdadcc,35,38),(0x15b1b9d2d3b1026f5fb208d2,35,41),(0x19ba5215fe0a9c68bdfc8b48,35,42),(0xa22aece2ccf7bfe76b14d65,38,49),(0x3448052365f7552c3db40d5,38,54),(0x1c7147484f47f36e5441db,39,44),(0x3060a910d1a9538a9e5e2d5,39,49),(0xc1284f6c30294ef2a51b13,39,52),(0x2b5b2883bd91ba79eb5df65,39,55),(0x74b8a76b4003894107790a4,39,56),(0x9f633d8bd61ab469daf3ce,40,43),(0x2297e8c432b0828b5dc74ec,40,47),(0x3128eaeeb559abfec704e7a,40,49),(0x1a2cea5e7380e139bb54e57,40,53),(0xa0ba52eabb1e8f7395afd1,40,55),(0x2008047c2755b60865326e2,40,56),(0x97daa5605d5d4dc3029b0f,40,57),(0x3b74facc7fc2cc83728e450,41,51),(0x58cc87f68203446b72adbd3,41,57),(0x3a4047657eb054efa424e3e,42,43),(0x7e6a2a695173b119e078149,42,49),(0xf713508e90bdddf3125cb4,42,51),(0xa49204e5b0e561807fd98aa,42,57),(0x12010883a671be007c8c9609,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t13739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13739

namespace W113Vega13.C00.N13740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x351714d692aa221ab01d8,0x110101000211,[.raw 2 0x35ddff5 10 0x1380130012c06013902]⟩,⟨2,0x1f54112d8d29da78942d8,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x4e41eca9965d4c80bfbc,0x110121000011,[.raw 2 0x35ddff5 8 0x133022404013902]⟩,⟨2,0x3649869c73a4ad36748dc,0x110101020011,[.raw 2 0x35ddff5 37 0x693864356434413201af3101cd2d232c0129049c24782301dc2201bc1d2c1905801b013902]⟩,⟨2,0xb95da67ae9065c38aef8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x286e38ec08abee3f46b04,0x111021000011,[.raw 2 0x357dff5 8 0x133020139022404]⟩,⟨2,0x10e7e654d79f7958e449c,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x4cdc1c0a5fcaeee59d4c,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013702]⟩,⟨2,0x643bf656bef9cbf3ab0e,0x1000100111102,[.raw 2 0x1fdf55f 6 0x13402013302]⟩,⟨2,0x19917c0c7e27d99ca025c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xa9230e78cf977d33a384,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x13b16dd34f822ac46136e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404013302]⟩,⟨2,0x1157096972f2177475708,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390201380130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13740.length) := [(0xc83c610bc0574071c313c,11,53),(0x4a0dce6f740d4b4e4440c,13,50),(0x8a3cd2672428f9a501378,14,56),(0x70cc658358a9d9a3c9ae0,16,35),(0x15e876e90edd528b312f4,16,49),(0x5f6cb1391eaef2bcdb5b4,16,52),(0x3acf12a1b93ccbb41cdac,16,53),(0x30572a96d92f7330a85a8,17,34),(0x51345d4cd3bd90892bcfc,18,56),(0xc01ce8109879194f51888,19,35),(0x6990c6b4d812145bb37c0,19,49),(0x1e4017dcaf932c6271628,19,56),(0x6c68712610faff3418c1c,20,49),(0xdb54f721a53c4a69a6638,21,36),(0x32f4f40fe205d8b3bb18a,21,51),(0x5e23a003df10033ad5b18,21,56),(0x1d564cb38bf69065b68a0,22,34),(0x275cc0a6125cf5dd3f9d0,22,35),(0xbd5a877ea4a7d6fa980d0,23,34),(0x1a6641ad989e3f07c24b0,23,49),(0x35ac0bc59c9af4d663168,24,24),(0x23df054acde8811d1714,24,44),(0x28d45b174fd9901c19b78,25,48),(0x2afe9704403d3a6ea2298,25,56),(0x3a4c4549c3e129c4372c8,26,34),(0xd2ba1f429782df4509320,26,35),(0xf76881b2b4e7f7c51ccc,26,50),(0x195ccdf03d80a059cb9a8,26,56),(0x44cc14fbcc4a1405b0774,27,44),(0x8db15539874c064b9cf20,28,36),(0x4bf5de6b958fdfb6b710,28,49),(0x218af750018ff55d7530,28,56),(0xd0e5ef60e634bcecb8008,29,35),(0xa6c6327c288b7696537a0,29,36),(0x1cfb193c86f5dcb041498,29,44),(0x18876e6e0048fcc6d8738,29,45),(0x16047b7f9357a3a59ad28,29,50),(0x35024a1e7831215bcf524,30,48),(0x71311c184655c613b88d4,30,56),(0xc0df37b14e74f298efd30,32,36),(0xe99bbd6528c6cf6b7170,32,50),(0x16f306d9ddba343b71574,32,56),(0xe8f5ea3cb86fae26f5688,33,35),(0x87ae69cf373ca6e2e01e8,33,49),(0x127344067521ee9757f5c,33,50),(0x4289ac3d82a73f58eae1c,33,56),(0x1eca0ee0926d157c8b54,34,38),(0x194cf95c1332a9e6e6278,34,39),(0xb04a4f58096b7b60084c4,34,52),(0xef100691302ccde0d9e4,35,40),(0x3b7eaf4c5b2775c66a1c,35,41),(0xe8f930272c58be62a870,35,42),(0x179fcc20a630135d1438,36,40),(0xaea49638b6b7966670110,36,48),(0x257e961c0dc4c39e754,39,39),(0x2399bf7b582c7d78b8,39,42),(0xba6295195d734f8f80f4,39,44),(0x2db51d2f75831999d430,39,48),(0x48b4698b6059fd343116,39,51),(0x9aebe91021f80120f9e,39,54),(0x2b8c93914483dde695a,40,48),(0x9fedc742098b395de222,40,49),(0x4b6320fd78c8772aecf6,41,49),(0x5db23098c7dd248820a2,41,56),(0xda5c16a80ad40da5212,42,43),(0x2f052f80e650b4af470a,42,48),(0x2153c50d83c883e3e4e2,42,49),(0x3437f1f20ff228000565,42,51),(0x904f5285dde8e08c42c,42,56),(0x794fe603c71c99b73b1d6,43,48),(0x4e4ed873c53327565da2f,43,51),(0x94e235203489ebddab14a,45,45),(0xf0aeb169a483323284f2,45,51),(0x1386e0dea8c9211bd5900,48,51),(0x6dc0b607d2b487ae154ce,48,54),(0x39cc460a75cb66dc433e8,49,52),(0x41d443e9f5a1fe0acf3bc,50,52),(0x1531b57de6f0f97e59938,50,53),(0xecb1295e4dd1ccb93e104,55,55)]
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
theorem conclusion : AffineWireTree.Solves t13740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13740

namespace W113Vega13.C00.N13744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xb9384c9db08c8cae340,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4767993e2df88b7aa98,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0xd01612c1401813524fc,0x110101020001,[.raw 2 0x35ddffd 35 0x138021e391e3701cd3601cd3501af2c0e2714231422701a10195e180c0e360d04ab1b]⟩,⟨2,0x685ea7c99b8001b4460,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0xda714def3f5935a2388,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x1a495bf312d8754177f4,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x1e11337fa66a71e88e24,0x1101001020011,[.raw 2 0x177dff5 27 0x137020538053505330f310f300a2c052b14231422081802151417]⟩,⟨2,0x1df7c3fa4347a2e44eb4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13744.length) := [(0x1cdb58fecec7397904720,2,57),(0xcf4b69550285f663f9e,11,54),(0x446fc2bcc84f5c3caf8,14,57),(0xce05a0666b34d05f7f0,18,20),(0xc6ad558880a1e65bd00,18,44),(0x1a1ad0b3a70522520530,18,53),(0x3bb762a9821b9251ecb0,18,54),(0x177065e2dcfadc0d082,19,44),(0x152b39a27f4e04941a9a,19,54),(0x21722195dd576a6cea0,20,24),(0x30991ebd71c204511138,20,36),(0x91e45c9fe4da086edc4,21,24),(0x1ded922918deee996f86,21,51),(0x2bc51c74f24f1b52600,22,24),(0x3f602afe2dc6604ce60,22,49),(0x1f8f1b6e6f4b7a07983c,23,24),(0x39a9004e10460c5ba7a0,23,34),(0x150dfb4066dc4fded6f4,23,56),(0x1b34686785ee8e1bd30,24,24),(0x7c62edc01a1f9bfbda4,24,25),(0xc6f8db62f236fea9a08,24,32),(0x157af04775de3488f1d0,24,35),(0x123d65378d362f75a4b6,24,43),(0x1fb93eff709799c00086,24,48),(0x135a8957a0c140de1e44,24,52),(0x158855ade9c51f22cf26,24,54),(0x4728f4c327af6edc6d0,25,29),(0x9687baee666017d68,25,42),(0xaff57ff3f9e319d5128,25,43),(0x3d41584f97bc0c8722c,25,44),(0x16b1ad931caaed1f848,25,54),(0x1eaf31483045919a6318,28,44),(0x24c256aadb5a8e7e96ac,29,36),(0x5e2c35d30cadf5fd0686,29,44),(0xf70a380dc562d9a2668,29,51),(0x3feadd88e30e61187de,31,49),(0x1daa4543acf44c590ba8,32,35),(0x19b4bf9877b0ef5ed254,32,49),(0x1a684e7071f3facc8d04,34,36),(0xdbe4f41f0e56a0a8bce,34,39),(0x120a6c9379cc653232e,34,42),(0x1664210dd8ec7718a9b7a,34,47),(0x488745ee3c809fb810fe,34,48),(0x2aa1e7dac75ae68b7aee,34,50),(0xe24085691f17bba373f8,34,52),(0x9a16cd8fce833c1acc4a,35,47),(0x475f22f41d058498e108,35,52),(0xd2610f9335da2f9610a2,35,56),(0x81c6df335aef3d3f1da2,35,57),(0x89074f8feaf619d69c2c,36,36),(0x29511088096f51a7652,36,42),(0x12239d8d4a35bd6c42f72,36,47),(0x12c4c8943260b30d6e028,36,55),(0x111b74621de06ceaa0,39,39),(0x5598f7703e5e0fb538c,39,44),(0xcd212e26f314870e3a,39,49),(0x52d9560d03f58e0a843,39,54),(0x257c212290cbbc336e6,39,55),(0x2a161f54987b80046f7,40,44),(0x7e5f9fa2a0548bc0c4a,40,49),(0x1dbfbd7332b8ddbcaaf,40,54),(0x20db0af8b2c64107f62,40,56),(0xa9676153bb3ad370604,42,43),(0x1f287d55ce88f14c361,42,54),(0xb216904a79d9295608fe,43,47),(0xa517c32fc16d72950cdf,43,51),(0x2fbbf2dbc1f19183b40,43,56),(0x5cfc9b1af93f42fcc832,44,44),(0x15a1b8ca9fd626460957,44,54),(0x84359caa1e4a9ddc9dba,47,49),(0xda858a71da08caf8749c,48,49),(0x2ddbe7739cce77db3bab,48,55),(0x2228629ab6b009baa82b,49,52),(0x345fe369ad8152a7fa50,49,57),(0x4189f7ad09d409b6fbc8,51,52),(0x3c87d7e6e3b09a1e9edc,51,53),(0x63294f435e20dd7ccfec,51,54),(0x4e4bf7c1108eb1de45fb,51,56),(0x2c250df483cecf137a5c,52,57),(0x2f0e2538b4c90f8bfee3,53,55),(0x2f97727f4c33d7de26e,53,57),(0x686674efcc8f0547be29,54,55),(0x6ef608b1b5253d3c6b2b,55,55),(0x2c94e463754c136946a4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13744

namespace W113Vega13.C00.N13745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x56ae73c390c3411347d1ffc,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x260759ecb4c208ea01a9fcc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4a96f6f6abe795294d84ed6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x11b76fce5c03284ddf07dee,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0x1efcbe93a084f5b7b237f30,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,0x24944714cee9997d2384484,0x1000100111102,[.raw 2 0x1fdf55f 6 0x13402013302]⟩,⟨2,0x1361440ed993405a2110424,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x5e25660446a81dfdeb9082e,0x110101020001,[.raw 2 0x35ddffd 30 0x138020f37323641350f33322c04270a230a22261a02191a180c0d01a519]⟩,⟨2,0xe0710a1d424cb64a861114,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x81b39c092bbca0c45cd95c4,0x1101001020011,[.raw 2 0x177dff5 27 0x137020538053505330f310f300a2c052b14231422081802151417]⟩,⟨2,0x498a68d18b385cce64753da,0x120101011000,[.raw 2 0x37ddd7f 25 0x131020a390538053605350a3032220218021606150a0e2315]⟩,⟨2,0x9db85386e4b0cf6301f0236,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0xa75d3e2c223d33413420a4,0x10110121100,[.raw 2 0x3dd775f 27 0x538053505330f310f300a2c052b14231422081802151417013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13745.length) := [(0x344441c7af93be0d8f4fff0e,11,53),(0xc0fe65c0421124f29bd9c60,14,35),(0x23c268f680575ac5fadca04,14,44),(0x1e918a144cae711ddb74e42,16,50),(0x1bb60837975258ef5087617e,16,52),(0x49ed92f2e09e7c79140be64,16,54),(0x53ee170d552f29d7553ce2e,16,55),(0x12bda35b028b0ba60a77f458,17,34),(0x11f8a1335541981bdf3d460,18,49),(0x648f18d47ce9a2d802f8f24,18,53),(0x1b4837010eaa4e926a8cbafa,18,54),(0x8b61c99753b15ad8ca38f62,18,57),(0x185ea982f4420ee6164bce60,19,54),(0x15ebbf8556d4fc9420435d28,21,34),(0x82b4b11734c47d350a21038,22,34),(0x4aefa9c462c01d35e838674,23,54),(0x41823b56c1f7f5a30424610,24,24),(0x45a538308858030abd7c2a0,24,25),(0x2920577e9af66bc3b3285be8,24,35),(0xa1cbe1b5144a6ad87e591a8,24,36),(0xc04484fab3d0e661732f3f4,24,45),(0x1922c1b3de75ee04e4925658,24,48),(0x3db3e683073660df66119b0,24,49),(0x160c9e4749347d66e9a183a,24,52),(0x29e4b75738421fa8e88b734,24,53),(0x43cdc3828024aff49fdc77c,25,55),(0x10fb77c31c0159a7d53b629a,25,56),(0x737d9c60392a23a4419101e,27,44),(0x21fe49775297ab3fc1b74306,27,45),(0xa8e472d9446a4539b89bee6,28,49),(0x301d9432d77de57cfac1860,29,35),(0x129e690b9293b5bdb227b598,29,36),(0xcc718ffec4ac49a83d86002,29,44),(0x264a4bce5fbf12999dc6186,29,45),(0x262fc67af174f8e7a524a8c8,31,34),(0xc72f741d2bff4f4360f81a0,31,49),(0x120a81613e5392ba3db0cc8,32,34),(0x63c7932246bb3876ee9b66,32,44),(0x1295f4d1eaa625e6636ed092,32,49),(0x55ba0b01432cb19cfc0042,34,38),(0x3491f0e8267b72d519419ea,34,39),(0x40f6fcf22f388e12d520c38,34,40),(0x7be099b5fcd252fcce102e,34,42),(0x2c691cd246fdbe73a8ebf804,35,47),(0x3925520d851eee7f753c0c4,36,39),(0x126b4e2d73285e1288740e4,36,40),(0x18d4631f42dbe7b0f05d17e2,36,50),(0x102eaa1ddb8568a3cd52ccb8,36,54),(0xe941f326de390b85a2e43,38,56),(0xd1e1ef1b025611317aa51,39,39),(0x3faa6569d381864028d71,39,42),(0x1e666bbf950eee4827299d,39,47),(0x77c279ac18f0ee40bc5af0,39,49),(0x32e9d9d924959af4fb8c9,39,52),(0xfbe3937071322da9ccad59,39,54),(0x2474f2b01cfa5ef90696625,39,55),(0x317b6fa2996c6dfa7282f24,39,57),(0xc67e4750fd0dfdc4dd67ec,40,48),(0x71b37800aa05bb9ae5dfd2,40,52),(0x1ce3cb90bccf79460ed4588,40,56),(0x452b4fc74dbc372ba49554,40,57),(0x1331639c49c2ad5f7ba3321,42,49),(0x453d39036934e456f4e38a,42,54),(0x1b66af66ac8a3bb928543472,43,43),(0x139a1840d3a0d69baca68ec7,43,51),(0x1569e1e9e99cbfd0b72fb9b2,44,44),(0x9e82e74ca75518bc0beee03,45,55),(0x2419f2d7b5e33cb8cc44a9d1,46,47),(0x1fd1e6e3878cb977ef65b3,46,54),(0x3b2795cb2762b0b6579d715d,47,57),(0x3e82c8de80d43fff70cc78c,48,50),(0x163fa375419315ce4dfa0937,48,51),(0xe29b1069961d8b054834c77,49,52),(0x41806ab754546911a6ef279,50,50),(0x1715af9ceb43a0b9dc770455,50,53),(0x68075d94ab7174e73582342,50,54),(0x12d33cfc4df9696db10370c0,51,53),(0x7698e5470b8cd3d2fe2b7f4,52,54),(0x1819ce7cfadf001810bb68a7,55,55)]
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
theorem conclusion : AffineWireTree.Solves t13745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13745

namespace W113Vega13.C00.N13746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,27514,0x1001102111000,[.raw 2 0x1f5f57f 14 0x1380131012f012c012b0a012d02]⟩,⟨2,0x2de44,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,27809,0x100102111100,[.raw 2 0x37df55f 25 0xf38053605340f310a2d142c0220021f021804121e15012b02]⟩,⟨2,49815,0x110101010021,[.raw 2 0x35dddfd 33 0x233719361e351e342831142e552d052b012902ac2478230a22521d02891b013802]⟩,⟨2,0x1f61e,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,54532,0x110101021000,[.raw 2 0x35ddf7f 31 0x1310205370a360a350a340a30052d0f2c3222041d021a0a190a180e0e2d1b]⟩,⟨2,0x30988,0x1101001010021,[.raw 2 0x177ddfd 16 0x13702013801310130012c012b02220c]⟩,⟨2,0x3e037,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d0201380131012f012c012b0a]⟩,⟨2,10781,0x10110101120,[.raw 2 0x3dd775f 16 0x13801310130012c012b02220c013702]⟩,⟨2,59980,0x1001010101120,[.raw 2 0x1f7775f 33 0x13802233719361e351e342831142e552d052b012902ac2478230a22521d02891b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13746.length) := [(9695,0,0),(19628,0,1),(19470,0,2),(19790,0,3),(19667,0,4),(19887,0,5),(19873,0,6),(20071,0,7),(20008,0,8),(19971,0,9),(19566,0,10),(19436,0,11),(19794,0,12),(9925,1,1),(19664,1,2),(19942,1,3),(19579,1,4),(19726,1,5),(19816,1,6),(19271,1,7),(19703,1,8),(20018,1,9),(19768,1,10),(19598,1,11),(20202,1,12),(9679,2,2),(20064,2,3),(19569,2,4),(19899,2,5),(19891,2,6),(19511,2,7),(19871,2,8),(20150,2,9),(19746,2,10),(19440,2,11),(20104,2,12),(29431,2,36),(9803,3,3),(19519,3,4),(19840,3,5),(19794,3,6),(19487,3,7),(19747,3,8),(19506,3,9),(19840,3,10),(19898,3,11),(19494,3,12),(9923,4,4),(19929,4,5),(19667,4,6),(20732,4,7),(20024,4,8),(19631,4,9),(19635,4,10),(19595,4,11),(18963,4,12),(9780,5,5),(19640,5,6),(19329,5,7),(19527,5,8),(19648,5,9),(19786,5,10),(19934,5,11),(20082,5,12),(9862,6,6),(19341,6,7),(19554,6,8),(19681,6,9),(19834,6,10),(19874,6,11),(19992,6,12),(10433,7,7),(19633,7,8),(19612,7,9),(19473,7,10),(19861,7,11),(19537,7,12),(9742,8,8),(19545,8,9),(19786,8,10),(19950,8,11),(19796,8,12),(9681,9,9),(19925,9,10),(20033,9,11),(19333,9,12),(9820,10,10),(19634,10,11),(20170,10,12),(9729,11,11),(19932,11,12),(0x113223,11,43),(0x1184af,11,44),(0xf9e6a,11,52),(0x285fab,11,53),(9430,12,12),(57156,15,44),(22405,16,49),(0x112475,17,34),(0x18e66,17,36),(0x8defa,17,49),(0x7108b,18,34),(66930,18,44),(89145,18,49),(0x521d1,18,52),(0x4eba2,18,54),(0x4717f,20,49),(0x2f85b,24,36),(19795,24,42),(0x545e8,24,43),(0x36708,24,44),(48032,24,49),(0x6c973,24,52),(0x84ddc,24,54),(98359,25,47),(0x30e7b,25,49),(25540,27,36),(0x228b3,28,36),(0x1c6ca,29,35),(950,29,40),(0x44675,29,44),(0x1c36b,29,45),(0x4c50f,29,51),(0x3daa1,29,55),(6830,31,36),(0x4f150,32,34),(57252,32,49),(93932,34,39),(0x8e5f4,34,43),(0x122934,34,44),(0x41c8ec,34,47),(0x181880,34,48),(0x1ef204,34,52),(0x1563ec,34,54),(0x3b010,34,56),(0x879bc,35,48),(0x27781e,36,47),(0x242236,36,48),(0x11fc47,36,49),(0xf6cc0,36,54),(0x40311,37,54),(12623,40,44),(22250,40,54),(6802,42,53),(0x2af7a7,43,47),(0x9583e,43,55),(0x72b7e,44,44),(0xa8eb7,44,47),(0x542a7,44,50),(0x299eb,44,54),(0x86376,44,55),(0x6291d,45,48),(0x7dae7,46,49),(7907,46,54),(0x293f6d,47,49),(0x1c811,47,53),(0x9f47b,47,54),(0x48a72,49,50),(0xec4b6,49,52),(0xb63d3,49,54),(0x2285a,51,52),(0x22486,51,53),(0xfc4d1,52,55),(0x19a84a,52,56),(0xe0c89,54,55),(0xf0d16,54,56),(0x2206d,55,55),(0x486b5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(569,![19,-13,-3,-13,35,-17,-17,40,-8,-10,-6,10,-15]),(402,![2,21,24,-25,-19,8,8,2,8,-23,7,14,-40]),(988,![40,-4,18,-18,40,-32,-25,17,-28,-25,4,30,-11]),(629,![7,9,1,-5,-22,12,2,13,0,-10,17,0,-40])]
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
theorem conclusion : AffineWireTree.Solves t13746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13746

namespace W113Vega13.C00.N13749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x11e2568c237805e188c48,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1a094ab08b8bbe2d4fea8,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x116a662da41d3d9b6908,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0x20112a770fc2c5ca96a00,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0xf0bb178c20ad8612f958,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x182509f35f961bd41a8c0,0x10110201100,[.raw 2 0x3dd7f5f 23 0x137020a36052e052c0a2302190413040e0a0c0a0b1413]⟩,⟨2,0x8b2d37e071c18dc5f300,0x1101001210011,[.raw 2 0x177ddf5 23 0xa36052e052c0a2302190413040e0a0c0a0b1413013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13749.length) := [(0x2a7420fec86e8c7614828,12,50),(0x971a920a4461682144b0,13,24),(0xa047bc7bf2500ce8230,14,27),(0x3287da403113bb55d848,14,39),(0xbda660be07d590f47b8,14,48),(0x53128a7c3c17dbd08f130,14,50),(0x56142789bb1c270fada10,14,57),(0xab6ce687480cd223908,15,54),(0x1bf166e710c58d194e70,16,16),(0x5b35bba7d924c68468d4,16,24),(0xb781d701caaac2df38d0,16,29),(0x252dcd8ea1fb235b8ca80,16,52),(0xe24e51fb6f3089be6408,16,53),(0x40d3586584db3e331fe98,16,54),(0x45db8141a9ede0bf4418,16,56),(0x19ace32a92b9d6494698e,17,44),(0x169693f81519b137aee98,17,49),(0x3bfd8cfc2d5e778daf570,17,57),(0xb5c706230c27dd214fac,18,24),(0x5cb9272959db10f90ab0,19,19),(0x3d18925921a9d129a7fc,19,24),(0x7ac6a169d34e298613b0,19,36),(0x2f3e2b797f057ed939230,19,44),(0x1534c0950b2ebdc22770,19,54),(0x36894c8158ff7d38f3868,20,44),(0x3de2fdb6496d2513b14e,21,44),(0x1ba94a8f359ff5ad634f8,22,24),(0xedd6a57f981bd227f9aa,22,57),(0x4a2423b69f8fd9ce2604,24,25),(0x16e73b24ce5c498f5cf28,24,32),(0x25fe4c5f16ee96a40a34,24,33),(0xcc28a6e3b9ba2e3ccda,24,39),(0x1c062b749a0d359f5256,24,41),(0x26f758fd5974bbf1e83c4,24,46),(0x1d74e041be95eabcd77da,24,53),(0x3d9cc8c4c0b4cc8632610,24,54),(0x6d80c85b55b62528160,27,29),(0x17d782238bb4c29d4828,27,54),(0x254dbc5935c49bd775b98,28,54),(0x1c2a9205a1db374a53f0,29,30),(0x1629ce347956a1e07160,29,42),(0x102189fb6aa2aae743822,29,44),(0x13c60d3cdcc9fcdebe8c0,29,50),(0x79bfc1c2df52a4973d78,29,51),(0x1d90b57b6ba68bd1965e8,29,55),(0x253bae1b8516a4d17260,29,57),(0x14b7b3962c91e734cb530,30,54),(0x1222250fb9d0689cda654,32,44),(0x5570380cad2ea62ecb628,32,49),(0x567855777c67cf9c1a4e6,32,57),(0x203acc3d3b665f4698700,33,34),(0x122e6b864625e4c4cc5c8,33,57),(0x5ba9a9be4554f941fbd0,34,39),(0x67ce12ebffdb1dc082170,34,50),(0x87884a0448f7c33279c40,34,52),(0xb2ccaa7e778cb554de880,36,46),(0x52961383adfc95fee9c0,36,53),(0x39741e10242ee06174de0,36,56),(0x3df74c2d2139bf3649c,39,39),(0x7455988f7366c990dbd,39,44),(0x19e21ccca552fda809dc,39,52),(0x122c481a3e2690c0f1c,39,53),(0x2cd4a7da5bfb90be3ea0,39,56),(0x27fd3df6ef6cb4a38f5c,40,54),(0x99ca69d1e5baefb3d30,40,56),(0x27f95c69b497f874be4c,41,54),(0x42df7b39f7a8931b0bbc,41,56),(0xa9b1964a0643a0d14dc,42,53),(0xdaf58a9d019017f550,42,56),(0x7207a545fc02ac43db1cf,44,44),(0x17171a285b021d475d74b,44,53),(0xa99d2a6d424c40afca866,44,54),(0x49b18ee331c5ad4c2462c,46,50),(0x1c024b5df8bb90720da10,47,49),(0xa54e056822283368dccc,48,49),(0xcd83be1871103eb5a2ec,49,49),(0x20837f800b1e36d8197b8,49,52),(0xa15cc456e89bcbe3d2d0,49,55),(0x391992ca42459b1d4efd,49,57),(0xab306046d3a5e57d3a1b0,50,54),(0x587a85b30fd223e385274,51,53),(0x41a09f6d2f62c044bb3e8,51,56),(0x43b65755ef7d8a7db79c8,53,55),(0x6cc55f6a7a2f927d82694,53,57),(0xb3622c9779b55885a96b4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t13749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13749

namespace W113Vega13.C00.N13750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x472df,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x21f43,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,60236,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,0x1b36e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,62597,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x1f2d2,0x1121001010011,[.raw 2 0x177ddf5 30 0x143914385a361435552e192c0a2350220e1d06133c0e0a0d018c19013702]⟩,⟨2,0x32a0d,0x10110201100,[.raw 2 0x3dd7f5f 23 0x137020a36052e052c0a2302190413040e0a0c0a0b1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13750.length) := [(10215,0,0),(20741,0,1),(20557,0,2),(20652,0,3),(20267,0,4),(20628,0,5),(20643,0,6),(20214,0,7),(20643,0,8),(20524,0,9),(20510,0,10),(20500,0,11),(20700,0,12),(10174,1,1),(20467,1,2),(20398,1,3),(20837,1,4),(20402,1,5),(20384,1,6),(20878,1,7),(20407,1,8),(20482,1,9),(20589,1,10),(20503,1,11),(20292,1,12),(10255,2,2),(20479,2,3),(20543,2,4),(20554,2,5),(20512,2,6),(20683,2,7),(20509,2,8),(20510,2,9),(20548,2,10),(20516,2,11),(20403,2,12),(10224,3,3),(20788,3,4),(20461,3,5),(20431,3,6),(20764,3,7),(20440,3,8),(20539,3,9),(20551,3,10),(20582,3,11),(20492,3,12),(0x2fcca2,3,34),(15389,3,49),(10023,4,4),(20763,4,5),(20766,4,6),(20020,4,7),(20704,4,8),(20561,4,9),(20478,4,10),(20571,4,11),(20952,4,12),(10243,5,5),(20411,5,6),(20757,5,7),(20471,5,8),(20532,5,9),(20549,5,10),(20564,5,11),(20393,5,12),(10210,6,6),(20829,6,7),(20444,6,8),(20527,6,9),(20591,6,10),(20551,6,11),(20401,6,12),(9897,7,7),(20840,7,8),(20585,7,9),(20391,7,10),(20443,7,11),(20766,7,12),(10233,8,8),(20493,8,9),(20590,8,10),(20511,8,11),(20322,8,12),(10283,9,9),(20567,9,10),(20581,9,11),(20569,9,12),(10249,10,10),(20478,10,11),(20563,10,12),(10306,11,11),(20725,11,12),(0xff03b,11,14),(0x27336e,11,44),(0x7f62c,11,50),(0x18ac02,11,53),(0xdc7dc,11,56),(0x73d33,11,57),(10363,12,12),(0x4bc62,12,24),(0x149256,12,46),(0xab515,12,47),(0xfdbd9,12,57),(88954,13,14),(5814,13,54),(0x5e834,14,24),(0x3a225,14,44),(0x2af32,14,50),(20722,14,53),(0x79a27,15,54),(76907,16,24),(643,16,39),(22759,16,49),(0x2950d,16,52),(22354,17,44),(0x828dc,17,54),(0x342a9,18,54),(0x826e2,19,54),(0x251b5,20,54),(0x56d33,23,54),(0xc8ad7,24,35),(11825,24,39),(75102,24,44),(0x35023,24,45),(0x2dd42,24,46),(0x4eb29,24,52),(0x38686,24,53),(0x799f1,24,54),(0x6d25c,24,56),(0x56480,29,44),(0x81b88,29,45),(83706,29,54),(16181,29,56),(88436,31,49),(0x277a3,32,49),(0x25596,33,49),(43950,34,39),(0x124366,34,48),(0x4f06c,34,50),(0xd9017,34,52),(0xefdf9,34,55),(0x40d8d,35,48),(69616,36,39),(0x3dd0a5,36,47),(95520,36,52),(0x6e9d3,36,55),(9370,39,44),(15670,39,49),(5233,39,52),(0x1019be,44,44),(0xa1037,44,48),(0x26660f,45,48),(0x4af13,46,46),(25054,46,47),(0x71d00,46,50),(0x677b7,46,54),(0x582c8,46,57),(45116,47,53),(0x4c680,47,54),(0x38818,47,57),(0x8df80,48,53),(0x410ee,49,50),(0xed54a,49,52),(0x1c04e3,49,55),(15091,50,53),(0x50d2c,50,54),(0x4252e,51,53),(0x9c51d,51,56),(0x2cd02,52,57),(0x73721,55,55),(0x19d79,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1075,![18,-20,-5,-15,31,-14,-16,40,-15,-3,7,5,-18]),(33,![3,17,40,-13,26,-25,-10,-23,10,10,-2,7,-3]),(2521,![3,-7,-11,6,16,-3,-2,-6,-12,7,-5,19,40]),(348,![21,23,-21,-2,1,-35,6,-1,5,-15,23,-40,20])]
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
theorem conclusion : AffineWireTree.Solves t13750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13750

namespace W113Vega13.C00.N13752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x23f9e2cfd9d085f2a0301e,0x1001120111000,[.raw 2 0x1f5f57f 25 0x1e390f3805360a310f2f0f2b0a25041d0e18020d3c15012d02]⟩,⟨2,0x6539be01bf2a2dfe55d1e,0x100102111100,[.raw 2 0x37df55f 15 0x13801340131012c0206020b012b02]⟩,⟨2,0x20b3749bffa1b8e04af0e8,0x1011012000011,[.raw 2 0x1d77ff5 15 0x12b02013801340131012c0206020b]⟩,⟨2,0xb2fa4472879ef3ce7d206,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x2861e381b55c76b71d09c,0x120101011000,[.raw 2 0x37ddd7f 29 0x131020a370a3605350a340a2c142b3222021d0218021502140c0e2319]⟩,⟨2,0x24ea335144ab017c0b90c,0x110102011000,[.raw 2 0x35dfd7f 12 0x1310201380134012c022b08]⟩,⟨2,0xa16318163d58e131ba3ce,0x110101012000,[.raw 2 0x35dddff 10 0x1310201380134012b06]⟩,⟨2,0x78f963cba5c1058408414,0x111021000011,[.raw 2 0x357dff5 32 0x1330202c5397d3501fa3401c82d7d2c03270226141f1419019618141005ee17]⟩,⟨2,0x101ed94aca8c1241767dde,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x17fd14448472a2d93db202,0x10110201100,[.raw 2 0x3dd7f5f 23 0x137020a36052e052c0a2302190413040e0a0c0a0b1413]⟩,⟨2,0x28cdc7731c5d129464fb2,0x1101001210011,[.raw 2 0x177ddf5 23 0xa36052e052c0a2302190413040e0a0c0a0b1413013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13752.length) := [(0x13c39db054e3e9200cb7d4,3,16),(0x1603047e74c134155cce14,12,14),(0x2aa1dde102da6534f0c4c,12,23),(0x3b0edc80cc4dfef3ad146c,12,24),(0x4b513f1fd93b99002ae86,12,39),(0xbc26ef35d5822c07137f8,12,40),(0x2f2588ef89e5d586d31efc,12,56),(0x1fd04d6b5de6a207f0c904,13,57),(0x22e9a61c15e391ea9c04a0,14,14),(0x1905788a669ffa382fab0,14,16),(0x1286dca927f5584d5d8900,14,50),(0x2ecfd83677dbe663379ae2,14,56),(0x22c35ca496262c777077bc,14,57),(0x7b14d93640456ec06eeb6,15,54),(0xf90644efcd1aea9e0c51c,16,35),(0x2b1687c8f7167ec87594b4,16,52),(0x315e95e4369b46f9f29b0a,16,54),(0x2a3d396d34f64b95a450,16,56),(0x4394d23d6c10bf1d558764,17,44),(0x149774f5ff5fb55da3d94a,18,54),(0x6c77a13e11e0e3b6151bc,19,24),(0x1c7fbb861438b67d2d7a54,19,47),(0x67cf6f6d3fc5daabf264f4,19,54),(0xda634fe2b533df46d9fce,19,56),(0x12b170a2a44300c707018,23,34),(0x680b1db2e81701a596d1c,24,24),(0xcd8260b3c6a0c8bd74be8,24,29),(0x6c0bd603d3e0a3a719601c,24,34),(0xc62f2005933628806948,24,39),(0xbdea65c90473872d4749c,24,44),(0x18f5df38dfc65bf761149c,24,47),(0x82195978a7c4e2a0f4382a,24,54),(0x1655ab8244021421539854,24,57),(0x18cdaf49ba39f70eb6ad36,25,47),(0x1acefd224d6962b9ff5434,28,36),(0xc23a4b76c51e108fee75e,28,54),(0x301b52a1f874488c0db1d8,29,36),(0x1629fe8c0e5a7e45ee35a,29,39),(0x4274477394f1e45af48f4e,29,44),(0x5d71c39b72e6b339cde0,29,47),(0x19f02ce688560a9cd28db6,29,49),(0x618732e625ce08f710ed2,29,52),(0x2147d08afa298d2817ccba,29,54),(0xae480136530df2d7eaf98,29,55),(0x315c18e93810da26f6b034,29,57),(0x789e0f5a36826567e52ef4,31,34),(0x3ae54a099b749b9bd85152,31,46),(0x58ec2d13fb0ad526b97760,31,54),(0x3774505f121d69e5f177d0,32,49),(0x15d6646f590744956bff18,32,52),(0x4ec570e67bba28a5ca9170,32,54),(0x1add3939081ff6e43df280,33,49),(0x2ba10ff1ce83b8ea6b2b6e,33,52),(0x4ed2806b3a9e7c878226e,33,54),(0x508529a9e2623a032b4744,34,57),(0xedad7f9953103246c3448,35,48),(0x9371f9b36d3c210bcb298c,35,56),(0x12865b522a2047ec17e728,36,39),(0x37f1e33821b9c329bea7,39,43),(0x7d0678d9a3fda2dd775ea,39,44),(0x29f89050c03776f6410e,39,50),(0x395280c1e9e504a125ff6,39,53),(0x14ea6586dbcf275a8486a,42,48),(0x28333e7a2b9c87ab458df,42,49),(0xcb0a6bc0dc0218ee7144,42,50),(0x3e62e557c07f2b42af1a,42,52),(0x272de4e072d378c505f412,44,44),(0x983eb024632899e4d764e0,44,47),(0x4939d748098c759ab70d8e,44,55),(0xd153a9c99a7100aaf47f5,44,56),(0x30c81f0571aea86014d011,46,48),(0x3533f2dee797c6154b65c8,46,56),(0x6f49f16d1996d9eb658b72,46,57),(0x4588493d31552726a27434,47,53),(0x93f5051b371610eba0d47e,47,57),(0x2482f7160a2515808c27e6,52,52),(0x2cfe77f47cbe25f59351,53,55),(0x31b6dfa1de9d3b4fe454ec,53,56),(0x83b905c6c6a93355ac07cc,53,57),(0xc61d044d2ea94715645519,55,55),(0x10c43bd23d0d452967156,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13752

namespace W113Vega13.C00.N13754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x285a962fefcfc04cc467be0,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0xfff5c54d144ce149290718,0x100102111100,[.raw 2 0x37df55f 15 0x13801340131012c0206020b012b02]⟩,⟨2,0x67c3e00bdc40750e290ac4,0x120100111100,[.raw 2 0x37df55f 31 0xf3a1e3914370f360535053419310a2c28220220041d02180c0f411b012b02]⟩,⟨2,0x204c3429a1852b43eae341e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013a02]⟩,⟨2,0x13db53ce0999d72f44c644,0x1011012000011,[.raw 2 0x1d77ff5 15 0x12b02013801340131012c0206020b]⟩,⟨2,0x9552dfdbc9e6ac328aec28,0x120101011000,[.raw 2 0x37ddd7f 25 0x1310205390535053405300a2b3c22021d04180815060e2815]⟩,⟨2,0x282fa41897c9c9643feed6c,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13702053a053605310a2302190413040e0f0f]⟩,⟨2,0xf0fa97188a1050528f74,0x110101012000,[.raw 2 0x35dddff 10 0x1310201380134012b06]⟩,⟨2,0x943dc53408fb6695e95e78,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4db98a880b6de011f8e326,0x1101001210011,[.raw 2 0x177ddf5 19 0x53a053605310a2302190413040e0f0f013702]⟩,⟨2,0x17e8d343e60faaf6e921aaa,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x18da58c9f21725ae410e36,0x1001100121001,[.raw 2 0x1f5f77d 10 0x12f0201350133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13754.length) := [(0x70a0dba4fe741e454c73dc,13,48),(0x18e705a8d71fda0f60f3d1a,13,49),(0x863c355dee420a39435b56,13,50),(0x496b08d046f3cd5a41f628,14,14),(0x42d7d9448cf166a9e297a46,14,48),(0x252410293dee835624a6ec6,14,49),(0x6e55439d681890351c34c54,14,56),(0x28249b95dfd5dc108449bc,16,24),(0x29deca2b4940f0bb375e5f4,16,48),(0x1e82d3e1b36d8f5ab5e0990,16,52),(0x2720473ec23fb6c31d1bd6c,16,53),(0x37ae70a05bfdb4ff1e0b86,16,54),(0x17c5f6ddaac31b33cc385be,16,58),(0x2b0994ace2ef753c0f9a52,17,47),(0x73262a48eec68fb4836110,18,24),(0x1400c0c34491fd87a99cc32,18,57),(0x405f380fab27c830473e770,18,58),(0x19323d00cfb5ed45b339da6,19,54),(0x97406f5caf1677a7d882a8,20,55),(0xf12e4425910a51d06ecd7c,21,49),(0x264b100dd5469bbda72355e,22,48),(0x4d9205e35152a1a7b721526,22,49),(0x67941bb275305bbdd159ce,23,43),(0x6a820c769c0a824e05f5258,23,54),(0xb9f456b0e2498874428a1bc,24,34),(0x2147412281a10f170affba,24,39),(0xdf17fde413647a56820a0,24,40),(0x7b0ff4965d33d366d3a4a,24,42),(0x1cbd0b7a955fc8b8c927b6,24,47),(0x5f1251d7c97992cd58479e6,24,51),(0x2785f3d9a54f0c06d8e42fa,24,54),(0x65d51628593ff6402c5bc,24,56),(0x558d25550f488bd600251c2,25,43),(0x32c9ffb7b62c76cdacf83ae,25,47),(0xfcc1921de4fed8a0599ce8,26,54),(0x59163679243b45a83dc3b0,26,58),(0xd361253e4f8d98534fc304,29,47),(0x200ee4ee6ab53d9ff44c4c0,29,49),(0x8b48be0330df2b2c5107bb8,29,50),(0x57d9759262a403bbea3050e,29,55),(0x24f12900a497e9ccdf12db0,29,56),(0x76181904bf608af3d6c8052,30,54),(0x81ed5c5d27d1f88bc2faf0,31,54),(0x154a1993b11034e1675924a,31,57),(0xc7c4eb67f533c4577b14f0,31,58),(0x9f0c17a09bc188fd7eebaf8,32,36),(0x5561472b14b0773c2963c2,32,47),(0x208fb8e8460eee859120354,32,52),(0x1068365a73fae7a93dac94,33,47),(0x16b23d330598d08f78878d4,34,48),(0x93934e3c9755f772043f86,36,38),(0x1fd474810679fc2b762316,36,39),(0x31cc0bc07205c078c32ef2,36,41),(0x114ef1c9ba02f09c239cd0,38,43),(0x96d140f0a04632cb2c825,38,47),(0x674a5dfd361dbbd8e8e66d,38,49),(0x68f413274353cf0228217,39,39),(0x492b7701cd5a93eaba53b8,39,43),(0xc8ee5825e5ab73d4f11599,39,44),(0x39b1061a1cefc771975112,39,49),(0xe7df6a2c37fcc1d68eecea,39,52),(0x2dc13be59cc43660aa78f7,39,54),(0x2eadd2a9b4efac1cedb2ee,39,57),(0x5e0951cdef2e40067b1ebc,40,48),(0x453fb5aa8cdf0e2b27585f,40,49),(0x2605b03ee424db4ba1c4ea,40,53),(0x17b39be07f296cf9f9c823,42,44),(0x9fb40c50895d8be664f55,42,47),(0x4e8b4c6c500ca378dce1cc,42,52),(0x703a6ec01274e7110e7550,42,57),(0xcbb6550e5660a548c4ef92b,43,43),(0x206f5ca14d40d91b8e256b8,44,47),(0xbffb5b09ac54ac9b74b2b5,50,53),(0x1bb75e9c70e8b07ca86e378,50,54),(0x1731ac6c9d2754720cb7135a,50,58),(0x680642aa0451f76bb50e410,52,52),(0x59cd3c245b25156cc68c195,53,55),(0x1cb31dfbab5e00a7c6785d5,53,56),(0x980a6d4e41ce4ec02f37f58,55,55),(0xb3715762bd78e88aa81802,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13754

namespace W113Vega13.C00.N13755
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13755.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1935b,0x1120100111100,[.raw 2 0x17df55f 23 0xf3905350a34142e052c282202140211060f2313013a02]⟩,⟨2,0x7be3c,0x11012000011,[.raw 2 0x3d77ff5 17 0x13a0201380134012e012c020c0206020d]⟩,⟨2,44564,0x1100102111100,[.raw 2 0x17df55f 17 0x1380134012e012c020c0206020d013a02]⟩,⟨2,382,0x120100111100,[.raw 2 0x37df55f 29 0xf390538053705350a341431052c28220220021d0218040f2319012b02]⟩,⟨2,17873,0x100102111100,[.raw 2 0x37df55f 15 0x13801340131012c0206020b012b02]⟩,⟨2,18749,0x110110201100,[.raw 2 0x35d7f5f 14 0x137020b040136012c012b020c08]⟩,⟨2,0x302ed,0x10110201100,[.raw 2 0x3dd7f5f 23 0x137020a36052e052c0a2302190413040e0a0c0a0b1413]⟩,⟨2,30633,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,73789,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,5941,0x1101001210011,[.raw 2 0x177ddf5 23 0xa36052e052c0a2302190413040e0a0c0a0b1413013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13755.length) := [(10753,0,0),(21897,0,1),(21984,0,2),(21761,0,3),(21763,0,4),(21880,0,5),(22090,0,6),(21176,0,7),(21788,0,8),(21793,0,9),(21710,0,10),(21324,0,11),(21893,0,12),(10854,1,1),(21573,1,2),(21774,1,3),(21704,1,4),(21685,1,5),(21467,1,6),(22315,1,7),(21767,1,8),(21716,1,9),(21831,1,10),(22171,1,11),(21556,1,12),(10814,2,2),(21793,2,3),(21827,2,4),(21718,2,5),(21538,2,6),(22048,2,7),(21764,2,8),(21733,2,9),(21790,2,10),(21982,2,11),(21729,2,12),(10864,3,3),(21770,3,4),(21755,3,5),(21807,3,6),(21709,3,7),(21758,3,8),(21759,3,9),(21737,3,10),(21731,3,11),(21756,3,12),(10924,4,4),(21799,4,5),(21875,4,6),(21453,4,7),(21747,4,8),(21808,4,9),(21761,4,10),(21489,4,11),(21924,4,12),(10864,5,5),(21680,5,6),(21874,5,7),(21736,5,8),(21751,5,9),(21792,5,10),(21832,5,11),(21773,5,12),(10699,6,6),(22208,6,7),(21756,6,8),(21723,6,9),(21862,6,10),(22060,6,11),(21755,6,12),(10666,7,7),(21817,7,8),(21784,7,9),(21654,7,10),(21530,7,11),(21625,7,12),(10874,8,8),(21764,8,9),(21759,8,10),(21784,8,11),(21782,8,12),(10880,9,9),(21768,9,10),(21775,9,11),(21763,9,12),(10862,10,10),(21716,10,11),(21785,10,12),(10822,11,11),(21647,11,12),(0x348afb,11,53),(0x25cf8f,12,12),(0x63a259,12,43),(0x3eac16,12,44),(0x2e53f9,12,52),(0x2d5a78,12,53),(0x186de0,12,54),(0x6bc50d,12,56),(0x23016a,12,57),(85090,14,24),(0x9a6ee,16,49),(23538,16,55),(0x11012b,17,36),(0x53819,18,57),(0x74f77,19,36),(78892,20,36),(40714,20,56),(0x1bec1,21,36),(0x5a1d2,22,36),(8894,24,34),(0x32c31,24,47),(61329,24,48),(0x6d75a,24,52),(0xfe8f1,24,54),(0x929ca,24,56),(0x544d1,25,47),(0xaac3a,25,54),(0x1a9eb,25,57),(0x22576,26,36),(0x66eb7,29,50),(0x89fbe3,34,36),(0x323cc,34,45),(8677,34,46),(0x1eddd,34,50),(0x51c0d3,34,52),(0xb2db9,34,53),(0x179911,34,55),(0x156fcb,34,56),(0x31a738,34,58),(0x7a1b2,35,46),(0xb7f19,35,54),(0xb037d,35,57),(84752,36,38),(0xcc4d6,36,47),(0x39dc0d,36,52),(0x1ab972,36,53),(0x1e9b1f,36,54),(0x170004,36,57),(32573,39,44),(64482,39,46),(23889,39,49),(0x1abc5,39,52),(9645,39,56),(12564,40,53),(54751,42,56),(67220,44,46),(0x65c97,44,52),(0x75983,44,54),(0x12065f,44,57),(0xfeb7f,45,48),(0x9c740,45,53),(0x165c08,45,54),(0x3c685f,46,52),(0x2f69f0,46,54),(0xbd789,46,57),(0xa8ad4,47,50),(0x11b0eb,47,56),(24171,47,58),(5423,48,53),(0x2883c8,48,58),(0x5f083,49,49),(0x86e63,50,57),(0x1269bb,52,52),(0x1f4a54,52,54),(0x326551,52,57),(0x4ee62,53,53),(0xeb671,53,55),(0x2eb485,54,56),(0x2ebb09,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1015,![31,-25,-20,3,11,-8,-31,40,-2,-2,6,26,-2]),(1158,![33,-40,-1,0,37,3,0,-37,1,1,-1,-34,34])]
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
theorem conclusion : AffineWireTree.Solves t13755 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13755

namespace W113Vega13.C00.N13759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x83021973bec55ad1b1fea,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x1990a41a89287597810ca,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x2ce1b0df3d60b6c278504,0x110102000011,[.raw 2 0x35dfff5 21 0x1370205350531052c052b0220041a0218020e0a11]⟩,⟨2,0x3b3077a10d032ad7edc7e,0x110201011000,[.raw 2 0x35fdd7f 21 0x1310228370535052c1422081a0e180215060e1411]⟩,⟨2,0x99c919f1248eb4b1b536,0x110021000111,[.raw 2 0x35fdfd5 29 0x12d020a350f340532053105300f2f052e14241e2202190e18040d2819]⟩,⟨2,0x220e1d5df45b0123eb4a,0x1001210111000,[.raw 2 0x1f7757f 31 0xa350f340532053105300f2f052e14241e2202190e18040d28190137020204]⟩,⟨2,0x7d1a92261d3138a106c2,0x1001120111000,[.raw 2 0x1f5f57f 29 0xa350f340532053105300f2f052e14241e2202190e18040d2819012d02]⟩,⟨2,0xb8b3328140acd3fe2014,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x34cb9a7e7840a8eb2272,0x1011010200111,[.raw 2 0x1d77fd5 19 0x12b0222020206013501320131012c0222020b]⟩,⟨2,0x1c0dbe82e7734d9371ace,0x100102111000,[.raw 2 0x37df57f 17 0x13501320131012c0222020b012b020204]⟩,⟨2,0x81cdb2c5fedafcf0a5d4,0x1001012100011,[.raw 2 0x1f777f5 25 0x28371935052c1422081a081906180215060e28130131020204]⟩,⟨2,0x2694a5cfffc6b6342cb6e,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x4ceb27cff3a29cf24b82,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040131020204]⟩,⟨2,0x90ab4ffe6d7824f93bea,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x166505222309ce10f4512,0x1001210100111,[.raw 2 0x1f777d5 21 0x28370535052c1422081a0e180215060e1411013102]⟩,⟨2,0x66e68e8ec0c62e9ccb90,0x100101211000,[.raw 2 0x37ddd7f 19 0x13501320131012c0222020b012b0222020206]⟩,⟨2,0x8d8f4f239c1436f6402a,0x1001011200011,[.raw 2 0x1f75ff5 27 0x28371935052c1422081a081906180215060e281301310222020206]⟩,⟨2,0x24e3af6f26dd17899c88,0x112011000010,[.raw 2 0x35f5ff7 8 0x13402012f020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13759.length) := [(0xc1c72ed3c671a30988b6,2,39),(0x128a06a6604b5536ffeae4,11,26),(0x156c5428bedff0c32d8330,11,33),(0x13d0337f338d6a3d6974,11,40),(0x4c0ff218e3e914df893f0,13,14),(0x1fb66361b846ff5189ae0,13,18),(0x3b27fbd988811bd23a90,13,24),(0x836a8be7d6af5a5f091fe,13,50),(0xbe69eb6f1a625053639e,13,52),(0x1cfa32208d743ee71c188,14,14),(0x24c056f4da5c48e9339c,14,16),(0x1f4071cfac85832632ec0,14,20),(0xb85eb74113ce593cc3a0,14,23),(0x23c9e6de018b39c3f13b0,14,31),(0x3213cb1dbec9c9cc00a0,14,39),(0x1053699916e99ffc9450,14,40),(0x4003474cb48262ec701e,14,42),(0x12e4ac696bbbfe595c0da,14,43),(0xfc8641bfc4eb76d6bf22,15,49),(0x1a4d893c0fb22f0b3e03e,15,52),(0x60e9a44539cc95bb7888,15,53),(0x11d2e5d9f5d64a1763138,16,26),(0x4dc9479215dbd9d3f052,16,47),(0x31cf2bb35f7e0a610be4,17,44),(0x26d7c0173004deee77d9e,17,46),(0x1f1d4fd408be57219354,18,18),(0x162483a7afd67fca67d78,19,35),(0xfd125a3ab5a6fdf9ff66,19,44),(0x123fc57a51dca3b53f1ba,21,52),(0x324b62ff74631a88ab95a,21,53),(0x7a6d214fbeacd1d79e238,21,55),(0x1577d3806dd9c613fcf4e,24,38),(0x1a48531d16bb279972898,24,44),(0xe6dfb29b26ea7393e2e0,24,52),(0x324b62ff74631a88ab95a,24,53),(0x324b62ff74631a88ab95a,25,44),(0xc78f5163aa7a44a5f6638,26,35),(0x13511eaf5f57f5eeed6ca,26,54),(0xf138bd13c1092652950e,26,55),(0x6d1ab1fc3125ff671fec,28,35),(0x14828f6e3a344142266e8,28,49),(0x3c77bb5932348be4f7306,29,44),(0x3657ca00b3e2f8fe29cb6,29,50),(0x1a4d893c0fb22f0b3e03e,29,52),(0x3a5926c13238a5deaa7de,29,53),(0x10abef143f5a9344820ec,30,34),(0x6d1ab1fc3125ff671fec,31,35),(0x2bb4549051629c8bb6df0,31,46),(0x3d5a4472e6f1595369ad6,31,49),(0x48ca2157c0da368683e30,32,44),(0xb7e51590a2c062d88ff5c,33,34),(0xd7d5d42898c834ab09b3c,33,35),(0xc60bda5dd278abe07580,33,52),(0xb91da98a0a3bb82322264,33,55),(0x36530be3b38f6b0bbbbe8,34,39),(0x351608abc0569467e5274,34,40),(0x758ce89903587be6d09c,35,42),(0x9a8fad4be82e48c03050,38,44),(0x6660a142f21385a51c8a,38,49),(0xad91a83ff31e810b3b2c,38,55),(0x36a9973a21208037e35d,39,44),(0x7c753f5022f95c864d5,39,46),(0x348626c8871c72b8af0,39,47),(0xc45f95829dda37d392b2,39,49),(0x348626c8871c72b8af0,40,47),(0x597da9b603737877ef13,40,49),(0x5e49cab7dd0b88d1ee12,41,53),(0xd35175021438ea39fe3f,42,43),(0x2675d0eec4a9ff8c3bd2,42,44),(0x115f484b302c3eb2481b,42,45),(0x28c7e93f79c1dab8becc,42,53),(0x3e287ff64dd5350adaa13,44,44)]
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
theorem conclusion : AffineWireTree.Solves t13759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13759

namespace W113Vega13.C00.N13761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2e58a2b8cb0816ffa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa01a295d5659706e0c,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x4ce9662d1602278ec,0x100102111000,[.raw 2 0x37df57f 17 0x13501320131012c0222020b012b020204]⟩,⟨2,0x44f168558dc2eab0a,0x1001020111100,[.raw 2 0x1f7f55f 8 0x137020133022404]⟩,⟨2,0xd7409b30ac9c32630,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x257e2b0882e8cc61be,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013302]⟩,⟨2,0x321b751ec3e27e79f2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013302]⟩,⟨2,0x13be3112dc7aad7064,0x1001120111000,[.raw 2 0x1f5f57f 29 0x536193519340a320f310a301e2f28243c2202191c180a0d5019012d02]⟩,⟨2,0xeef18e6acadee1856,0x1010010201111,[.raw 2 0x1df7f55 16 0x1380130012b0223080134012f012c06]⟩,⟨2,0x1a737523d49fdce5a0,0x1011012000111,[.raw 2 0x1d77fd5 17 0x12b020204013501320131012c0222020b]⟩,⟨2,0x79675a5866f881ca0,0x110121000011,[.raw 2 0x35ddff5 8 0x133022404013702]⟩,⟨2,0x11419e59ac1e56e704,0x111021000011,[.raw 2 0x357dff5 8 0x133020137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13761.length) := [(0x17e12ef115698a65d2,2,39),(0x3125a94d10fe09ce8a,2,42),(0xb4bfcd73b6f65ca162,13,49),(0xa71ef88010e2634f3e,13,50),(0xa4eb01a591f7c3350,13,53),(0x1a932ba51fadbe59d8,13,56),(0x37f68e57e7f5c5df30,14,14),(0x13d9c2182257dca762,14,52),(0xac866248e5d01ad4cc,14,53),(0x22a7fd9c05cd1a00e0,15,47),(0x705d8a8b1625d8a3e6,15,50),(0x22ec3ecc3ec2242118,15,56),(0x1b3ebde9c4069805a,16,56),(0x2cf5f225b9d87ce260,17,34),(0x9950d8875745c4ebe,17,56),(0x127ebabbfb80e553c3c,18,34),(0xb0dcc88b5586fc7570,21,36),(0xc01bc20c037b49ba78,22,34),(0x842f0d0f8e65bf660c,22,43),(0x338cbda0822a76ffc4,24,24),(0x126aa322deba91425c,24,25),(0x9099c6c0d59203ab28,24,34),(0x8c04db3b0115b53f5c,24,36),(0x297d7d8f606234e56a,24,47),(0xeffd458adffafcc0a4,24,49),(0x2c9e7c33c0e89df570,24,50),(0x12af7978667f3839ea,24,53),(0x63f84a4f8ec14aea48,25,36),(0x3c122cfd8a622d750c,25,47),(0x1bf406f63429ebe7d0,25,53),(0x12d7ab120b071b847e,25,54),(0x1102192090d3db05bcc,26,36),(0x7bf5050c4f639b688a,26,47),(0x4d214a49b07289763a,26,52),(0x60d7dfb4dfc7be15bc,26,53),(0xe5f737ecccef3cc468,26,56),(0x1aae10ec96b2e34dd8,28,34),(0x1b5ee4f5daf347ca5c,28,48),(0x22384cf37cc07fc408,29,29),(0x143fd013c3ce682a742,29,44),(0x59fd0654286a84ba7c,29,48),(0x24348dd51eaf0ec84a,29,49),(0x12c41f2981ca9eb63b4,29,50),(0x50ef7a9ea5ac59a212,29,52),(0xe56b2251c6eb9c0802,29,53),(0xfd34138243f3a03490,31,34),(0x209e9e6cf90577cc70,31,48),(0x15dd9f8bfb67b74b008,32,36),(0xacf7b8457ccf213ec,32,47),(0x7ce0cbc70e0760e7c,32,56),(0x28521489706cc18834,33,36),(0xcfa6dce8f3b152aa94,33,56),(0x27c350384847b626b6,34,39),(0x32755a70524c4dde54a,34,49),(0x391e2217f602adbfea,34,53),(0x11f219cde008edf9b20,36,44),(0x98e75c6d08e3fb5a3,39,48),(0x176653646295945b3,40,47),(0x2cbe18b19e875e882,40,49),(0x1aa7765766a30721,41,47),(0x4a185833af977593,42,42),(0x11d504245d0cd0d2e,42,48),(0x23470e375bec2e6628,43,43),(0x38336eaf284e9c1af8,44,44),(0x43426f8d052a88d4af,44,49),(0x28715044558b0fd8022,44,53),(0x70769de1552b3be2a5,44,54),(0x7aa11af65fc0f550d,45,50),(0xb74ac9f0169aa6772e,45,52),(0x655c43adfe78c27151,47,52),(0x549d593cdcaa764602,48,48),(0xafaae81df52e5e7d90,48,50),(0xebb9f0c5046b74222a,48,51),(0xdfaf2d206a935ee707,49,49),(0xcae595a3ae84501fa,49,50),(0x107f85b2ca056a7f263,50,55),(0x1869fdbb706425efa30,52,55),(0xa83d2fd13a4a936edd,53,54),(0x40cc6161246f0aa2d6,54,54),(0x35c3d875deb7c19f7f,54,56)]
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
theorem conclusion : AffineWireTree.Solves t13761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13761

namespace W113Vega13.C00.N13763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4014c616f95063970,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x3e46be336ad1c3274,0x110101020001,[.raw 2 0x35ddffd 8 0x139020137020104]⟩,⟨2,0x294576f3067813a00,0x1001010121100,[.raw 2 0x1f7775f 25 0x137020a3905380a360532052d0a2414220421041d02192315]⟩,⟨2,0x1dcefcc07981b8300,0x110102010001,[.raw 2 0x35dfdfd 10 0x1390201350202020106]⟩,⟨2,0x32ccdf9315a4ebf0c,0x11012000011,[.raw 2 0x3d77ff5 10 0x13802012c020c020306]⟩,⟨2,0x2aae99d84af8edf0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2a93d01c5aa2c77cc,0x100102111000,[.raw 2 0x37df57f 17 0x13501320131012c0222020b012b020204]⟩,⟨2,0x1ca4af65cfa9a458c,0x1001120111000,[.raw 2 0x1f5f57f 29 0xa350f340532053105300f2f052e14241e2202190e18040d2819012d02]⟩,⟨2,0x91a3a1756bb79f4,0x1100102111000,[.raw 2 0x17df57f 19 0x1350132012e012c0222020c020d0138020204]⟩,⟨2,0x1cf42a7f52e5f3200,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013302]⟩,⟨2,0x3ba11040d884e40a0,0x101101210000,[.raw 2 0x375ddff 14 0x134012f012c0601300223020c06]⟩,⟨2,0x162a9f28863857bec,0x110121000011,[.raw 2 0x35ddff5 8 0x133022404013702]⟩,⟨2,0x76dec0c691a50f88,0x111021000011,[.raw 2 0x357dff5 8 0x133020137022404]⟩,⟨2,0x139bdfa18debe834c,0x1010010201111,[.raw 2 0x1df7f55 14 0x1300223020c060134012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13763.length) := [(0x6db7aaa141eb74e48,11,26),(0xafbd91e2aaf83428,12,15),(0xa59ad1f2aa8730750,12,26),(0x8370778b9f67a3f72,13,50),(0x2b5eba95ac4956660,13,53),(0x4e8e2bb75f7641830,14,14),(0xaa2790c006f3a4e8,14,57),(0x2a80323c1037155bc,15,50),(0x97807f3bb9b64874,15,53),(0x108cb940f8c646080,16,16),(0x1ca7a29a4df1a6550,16,35),(0x51c14fc0e84480fc,16,48),(0x9cd0d4a9b34a975ec,16,49),(0x8530295a873170854,17,44),(0x4e7c43c87249e0c08,17,50),(0x42db1a138f7608998,17,54),(0x32e5f4844393f2f04,18,49),(0x3b6de610a00e5f688,19,44),(0x11c9bcde6946f07398,20,36),(0x41963590f508b5e50,21,36),(0x222e8a35ec395fd30,22,34),(0xb96217bb9a3fe5a38,22,36),(0x14f78ca985a319c88,22,48),(0x3fcf8e5d64a895198,23,34),(0x59e42a4725796b840,24,24),(0x134909e386b74a3d8,24,25),(0x8f21773800523f78e,24,50),(0x2a96be14174219c0c,24,52),(0x3743ea191d2a74f70,24,53),(0x2c6417d2dc0e7cb54,24,54),(0x3eeeacace819989a8,25,52),(0x88199d4cbd7d9dbe0,26,34),(0x289254e8c4d847c44,26,47),(0x9b3e92b79abc3c03e,26,50),(0x22814f27ca300afa4,26,53),(0x75527abb55b8f00bc,27,53),(0x79d879040dc933030,29,36),(0x4c95ed356c33b1d4c,29,44),(0x3860c07c3471c7418,29,50),(0x65c7328814fbc5060,29,53),(0x2983be9e478c4fab4,29,54),(0x177d654eafdb8ba910,31,34),(0x55a2e687fb7a40ec,31,57),(0x7890a9638cbdb0030,32,36),(0x6ff3dd2cca13d56b0,33,36),(0xa61c8b11103e5ebc,34,40),(0x83dc2abf9d4943fc,35,39),(0x47c0352d316cf1f8,35,42),(0x46ba62de375d4a4e18,35,47),(0x2c016a9a3f7ecc340,36,54),(0x721eb6b551a91a34,39,44),(0x105d1f7e41d3d1c4,39,54),(0x36c2d59abde9232a,39,57),(0x1f1b80b5add05fbc,40,57),(0x2ca291a3773a5676,42,49),(0xa3cd308140f8e48a,42,54),(0xa9767adcd80a710c,42,56),(0x3e5b9928cfee820cc,44,44),(0x5debdcaa08d670d0f,44,50),(0x47fdffa095492e45e,44,52),(0x32c01c5c9cf749764,44,53),(0x2418dcf8da1995ea6,45,48),(0xde9f1793991d750,45,52),(0x5fb3a89c41ddbb388,46,57),(0x139f8c4255e0b75518,47,54),(0x10673b76f27cbe7790,49,50),(0x19cd411dcb3e776858,49,57),(0x6805911259cd0c09d,50,50),(0x6dacaca530a3b7206,50,52),(0xa1b71cb62e61158b8,50,54),(0x752547fb10b224c2,51,53),(0x6fcd7f7994f7225c0,52,52),(0xae21831e07cc15dc,52,53),(0x6308f84b4b8b77228,53,55),(0x447c847f609655af8,53,57),(0xc3be73082f39bfb6,54,54),(0x6664f650b0fb722f4,56,57),(0x61e3cb15d5953ae1c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13763

namespace W113Vega13.C00.N13764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x18a25,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x20865,0x110101012000,[.raw 2 0x35dddff 8 0x131020139020004]⟩,⟨2,0x18757,0x110101012001,[.raw 2 0x35dddfd 8 0x131020004013902]⟩,⟨2,40911,0x1001010102110,[.raw 2 0x1f777d7 8 0x139020131020004]⟩,⟨2,0x33b68,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013302]⟩,⟨2,47073,0x11021000011,[.raw 2 0x3d7dff5 10 0x1380201370224020b06]⟩,⟨2,77112,0x11012000011,[.raw 2 0x3d77ff5 10 0x13802012c020c020306]⟩,⟨2,15167,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,14920,0x1011010200111,[.raw 2 0x1d77fd5 19 0x12b0222020206013501320131012c0222020b]⟩,⟨2,84680,0x1011012000111,[.raw 2 0x1d77fd5 17 0x12b020204013501320131012c0222020b]⟩,⟨2,0x216f6,0x1001102111000,[.raw 2 0x1f5f57f 14 0x1390138012f012e012c0a012d02]⟩,⟨2,7090,0x100102111000,[.raw 2 0x37df57f 17 0x13501320131012c0222020b012b020204]⟩,⟨2,370,0x111021000011,[.raw 2 0x357dff5 8 0x133020137022404]⟩,⟨2,29604,0x1010010201111,[.raw 2 0x1df7f55 14 0x1300223020c060134012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13764.length) := [(19416,0,0),(39093,0,1),(38495,0,2),(38292,0,3),(39086,0,4),(38770,0,5),(38735,0,6),(38161,0,7),(38731,0,8),(39048,0,9),(38126,0,10),(38955,0,11),(38134,0,12),(0x1fe93,0,34),(19089,1,1),(38346,1,2),(38317,1,3),(38593,1,4),(38936,1,5),(38903,1,6),(38696,1,7),(38634,1,8),(38547,1,9),(38797,1,10),(38706,1,11),(38689,1,12),(19429,2,2),(39043,2,3),(38361,2,4),(38603,2,5),(38594,2,6),(39066,2,7),(38632,2,8),(38397,2,9),(39029,2,10),(38448,2,11),(39103,2,12),(0x7d5878,2,36),(0xa38d5,2,50),(38581,2,53),(19660,3,3),(38178,3,4),(38457,3,5),(38534,3,6),(39279,3,7),(38603,3,8),(38256,3,9),(39260,3,10),(38327,3,11),(39322,3,12),(19396,4,4),(38862,4,5),(38857,4,6),(38495,4,7),(38679,4,8),(38760,4,9),(38566,4,10),(38809,4,11),(38442,4,12),(0x1f3aa,4,53),(19336,5,5),(38717,5,6),(38465,5,7),(38702,5,8),(38850,5,9),(38463,5,10),(38817,5,11),(38419,5,12),(19333,6,6),(38466,6,7),(38695,6,8),(38841,6,9),(38430,6,10),(38781,6,11),(38436,6,12),(19459,7,7),(38662,7,8),(38503,7,9),(38839,7,10),(38484,7,11),(39021,7,12),(19345,8,8),(38673,8,9),(38679,8,10),(38671,8,11),(38647,8,12),(19366,9,9),(38648,9,10),(38805,9,11),(38482,9,12),(19370,10,10),(38510,10,11),(38938,10,12),(19394,11,11),(38445,11,12),(64717,11,26),(0xae0c9,11,48),(96371,11,54),(0x33d030,12,12),(0x84dca,12,26),(0x73ecd,12,46),(0x5da38,12,54),(0xb95ee,14,35),(70207,14,57),(22470,16,34),(0x37833,18,34),(0x25e91,19,34),(12849,20,44),(0x41251,22,34),(0x3a5ed,24,44),(0xa295a,24,57),(0x591a7,25,47),(0x1e1a7,26,34),(6823,26,52),(0x3cb63,29,45),(0x54677,29,50),(0x84775,29,53),(0xa24dd,30,34),(0x27cc6,31,34),(0xb8340,33,36),(0x4ca257,34,36),(0x249c9,34,44),(0x359763,34,47),(0x6accc,34,50),(0x2e02bc,34,57),(0xfcc76,35,36),(0x2d669,35,46),(0x7b73a,35,47),(0x268027,35,49),(0x95aa3,35,53),(0xf5ff7,36,44),(0x214f29,36,47),(0x1e28d0,36,48),(0x461560,36,49),(0x11b760,36,54),(0x233164,36,55),(0x461114,36,56),(14124,42,45),(0xc3557,44,44),(0x126dee,44,47),(0xc4e8f,44,49),(0x3fd81,44,52),(0xeb44b,44,54),(0x4b673,44,56),(37644,44,57),(0x580e7,45,52),(0xc4d46,46,47),(88300,46,50),(0x11ee73,47,49),(0xd01f6,47,50),(0x11f892,47,55),(92576,48,52),(0x9e457,49,49),(0x272ea,49,50),(0x3ae23,49,53),(0x94e31,49,57),(0xabddd,50,54),(0xf6ebf,50,55),(0x53733,52,55),(26936,53,54),(0x3b489,53,56),(0xf26d8,54,57),(0x53035,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58862,![1,0,-2,0,4,-2,-2,4,-1,-1,-2,1,1]),(562,![27,-40,-17,-18,-15,14,14,14,-4,-16,22,-4,13]),(34408,![4,1,1,2,-1,-1,-1,-1,-1,0,1,3,0]),(480,![29,9,-23,-40,20,13,13,-26,2,17,-23,17,-30])]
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
theorem conclusion : AffineWireTree.Solves t13764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13764

namespace W113Vega13.C00.N13766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4b6c5e624df48,0x110101010002,[.raw 2 0x35dddff 10 0x137020136020c020106]⟩,⟨2,0x1dc51456f88c0,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b0205360535053205310f2c02210220021a021102101915]⟩,⟨2,0x132e0116fa0c4,0x120101011000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x1c0f646f07bac,0x100102111000,[.raw 2 0x37df57f 17 0x13501320131012c0222020b012b020204]⟩,⟨2,0x1481cdaa04e30,0x1001120111000,[.raw 2 0x1f5f57f 29 0xa350f340532053105300f2f052e14241e2202190e18040d2819012d02]⟩,⟨2,0x1f25c0769d08,0x1001010101112,[.raw 2 0x1f77757 10 0x136020c020106013702]⟩,⟨2,0x13304cbf811c0,0x1010010201111,[.raw 2 0x1df7f55 14 0x1300223020c060134012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13766.length) := [(0x807594f50e378,1,1),(0x3d0c7bf452698,1,25),(0x12e3adc9888930,1,44),(0x4ed5f4a92633c,1,45),(0x68cb31ab67708,1,53),(0x81957479df3cc,2,50),(0x1b2dd8b35b2000,4,50),(0x23429b08221c7c,4,54),(0x2660c895f01420,10,36),(0x338cce57f8b20,11,29),(0x11663230921f74,12,13),(0x970e4d7d92de0,12,14),(0x123a295fac842c,12,24),(0x2a50ec00e592c,12,25),(0x1256026dc7a998,12,26),(0x2d79632d12638,13,36),(0x3ff20ce6edb50,13,50),(0x40e2531ed6e5e,13,52),(0x17004909ec2d4,13,54),(0x16532a80f85b0,14,14),(0xd37bae4132c0,14,43),(0x11518fb1b88a0,14,45),(0x30c7bc98e1670,14,48),(0x4dc972072da2e,14,52),(0x5258ee92470,16,16),(0x68c0fd9d004a0,16,34),(0xf7384b7ff320,16,48),(0x4158ba9e35a3c,16,49),(0x66fc161a19b98,20,36),(0x989b9be69fcc,21,52),(0x46f02527d9570,22,34),(0x2925bdaa7b384,24,24),(0x905ee6b4c660,24,25),(0xc44c282c90a8,24,29),(0x1d1a0c5cc65e4,24,34),(0x68bb976e621fe,24,44),(0x2bf37f6c67b28,24,47),(0x401592731094a,24,50),(0x9b5774da95e9c,24,52),(0x29a517af1ea42,24,55),(0x201bf9424d27a,25,52),(0x9bf91c3c6b2cc,26,34),(0x5ec7f409f5054,26,50),(0xa812a6f10b24,26,52),(0x80dd679218d0,26,54),(0x3f36f50465fa8,29,36),(0x685e185e3a09c,29,44),(0x1a48135c5d9a4,29,49),(0x2e26f535bd63a,29,52),(0x3f6d99a9914e8,31,34),(0x2995bb7df2650,32,36),(0x79a3df32d078,33,52),(0xa713afd3ea5e,34,39),(0xa031e9fd6c214,34,46),(0x5c2588bcf956c,34,48),(0x16269300ba1dc6,34,50),(0x109e7d1aea5308,34,53),(0x54365ca9a454,35,39),(0x6cf2b00bd760,35,42),(0x186daeef34d52c,35,54),(0x1d50645f5bc800,36,43),(0x2d3c0107acdc,36,46),(0x4df1aeb005a84,36,49),(0x331cfac7d1bac0,36,55),(0x28ddebe493d6,39,44),(0x40ecaebb176c,39,45),(0xf132a8d95dce,39,49),(0x28d383a51d2,42,45),(0x20aa82bf0f566,43,52),(0x77cfb0d6b089b,44,44),(0x7c5b41fa47cbb,44,46),(0x1a9adaf2705d0,44,47),(0x51aad3dcae13f,44,50),(0x3d4d96986991,44,53),(0x41226b80b074e,45,54),(0xea86233c5d1cb,46,50),(0x27c93e9c29a29,46,54),(0x9cf41c92dab25,47,52),(0x154e803e4e387a,47,55),(0x26613aa66f406,48,48),(0x5d39b507e49fa,48,52),(0x6edabf0b32023,49,50),(0x96af09c7f5403,49,54),(0xf638f134e81f7,52,55),(0x1c24f8d289808,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13766

namespace W113Vega13.C00.N13767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3a42d,0x110101012001,[.raw 2 0x35dddfd 10 0x131012f012d06013702]⟩,⟨2,0x46012,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020537053605350a320f2c022104200211020f1e13]⟩,⟨2,1743,0x1011012000111,[.raw 2 0x1d77fd5 17 0x12b020204013501320131012c0222020b]⟩,⟨2,0x3d18a,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,67936,0x1001120111000,[.raw 2 0x1f5f57f 29 0xa350f340532053105300f2f052e14241e2202190e18040d2819012d02]⟩,⟨2,68873,0x1001010102110,[.raw 2 0x1f777d7 10 0x137020131012f012d06]⟩,⟨2,85823,0x1001010102101,[.raw 2 0x1f777dd 10 0x136020c040131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13767.length) := [(1749,0,0),(2315,0,1),(2237,0,2),(1703,0,3),(3065,0,4),(3650,0,5),(2890,0,6),(3555,0,7),(3823,0,8),(4222,0,9),(2368,0,10),(2128,0,11),(3774,0,12),(2529,1,1),(3442,1,2),(2638,1,3),(3266,1,4),(2915,1,5),(2467,1,6),(3314,1,7),(3958,1,8),(2501,1,9),(3247,1,10),(3079,1,11),(4015,1,12),(1479,2,2),(2466,2,3),(3522,2,4),(3000,2,5),(2708,2,6),(3671,2,7),(3106,2,8),(3830,2,9),(3025,2,10),(3370,2,11),(3456,2,12),(0x46298a,2,36),(0x1d58be,2,44),(0x255cc2,2,50),(0xb9ee8,2,52),(0x296524,2,54),(1103,3,3),(4200,3,4),(4144,3,5),(3262,3,6),(2583,3,7),(4030,3,8),(3034,3,9),(2337,3,10),(3046,3,11),(3396,3,12),(1074,4,4),(2599,4,5),(3831,4,6),(2776,4,7),(2646,4,8),(1917,4,9),(4143,4,10),(0x191087,4,11),(2631,4,12),(0x15b1e6,4,36),(0x18821e,4,47),(0x253fd8,4,50),(0x1f1bb6,4,54),(959,5,5),(3133,5,6),(3800,5,7),(2072,5,8),(3526,5,9),(3795,5,10),(3591,5,11),(3055,5,12),(1483,6,6),(3133,6,7),(2996,6,8),(3787,6,9),(2637,6,10),(3276,6,11),(3222,6,12),(1339,7,7),(3278,7,8),(3036,7,9),(2815,7,10),(2610,7,11),(2619,7,12),(1720,8,8),(1277,8,9),(4182,8,10),(3517,8,11),(4175,8,12),(1895,9,9),(3457,9,10),(3386,9,11),(951,9,12),(1045,10,10),(2573,10,11),(3584,10,12),(0x8f27fd,10,36),(0x6a782,10,54),(1292,11,11),(2637,11,12),(0x32603,11,26),(0x91be9,11,29),(42853,11,35),(0x16e016,11,43),(1729,12,12),(0x13d19c,12,45),(0x19515b,12,54),(67160,13,14),(75,13,29),(65057,14,52),(0x64175,24,34),(0x40696,24,36),(0x2ecfd,24,47),(0x215b0,24,50),(0x9c9d1,24,52),(0x4a5ae,24,55),(0x17c750,26,34),(0x786ee,26,36),(0xc0121,29,34),(0x3fa27,29,36),(0x67023,29,44),(0x4dc0c,29,45),(0x5ec25,29,49),(0x4e3da,29,50),(12320,29,52),(0x7b06c,29,53),(0x323ec,29,54),(0x40263,32,34),(76514,32,44),(0x261af,33,44),(0x1c721,33,49),(0xcbee0,34,34),(0xcfaf9,34,35),(0x3770a8,34,44),(0x2294b8,34,48),(0x253aba,34,49),(0x48707,34,52),(0x31e62,34,54),(0x39f074,34,55),(0xd94f4,35,44),(0x541e27,35,49),(0x1a1089,35,54),(0x5d2fe,36,43),(0xb2ee3,36,46),(0xe74f1,36,48),(0x225e60,36,49),(0x41df0,44,44),(0x5ad39,44,46),(0xd03db,44,47),(0x1b4ae1,44,49),(0x1207b5,44,55),(0x3a7ed,46,50),(0xbd6fa,46,54),(0x38f9e,47,49),(0xac73c,48,49),(0xc2c33,48,52),(0xa965c,48,53),(0x7f941,49,49),(0x4e052,49,50),(0x61436,49,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(741,![40,-38,-8,-5,-4,4,4,3,-4,-6,2,-2,-1]),(186,![13,26,1,-34,-39,-5,-5,24,-16,-14,40,26,31]),(135,![40,-17,-24,15,29,-19,-19,15,-11,11,-8,22,23]),(395,![40,-4,17,12,-15,7,7,-16,-11,-25,9,3,-14]),(30871,![2,-1,-1,-1,2,1,1,-1,3,-1,-4,-3,0]),(129,![2,30,-1,-1,-3,-11,-11,3,30,-38,13,-3,40]),(628,![28,-27,-40,-25,5,-4,2,28,-6,3,9,10,7]),(1454,![15,-7,14,-28,-5,30,12,-13,-5,-23,-1,3,-40]),(1270,![26,14,15,25,-40,-32,7,17,-30,-15,37,10,-15]),(0x18d7e,![4,-1,-3,0,1,-1,-1,1,0,1,-1,0,2]),(878,![40,-15,-30,0,6,-5,-5,8,1,9,-9,-2,16]),(0x361fb,![2,-3,1,0,-1,1,1,-1,1,-1,0,-1,-4]),(888,![28,24,17,-26,-40,-6,-6,23,-22,9,22,2,-7])]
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
theorem conclusion : AffineWireTree.Solves t13767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13767

namespace W113Vega13.C00.N13769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x95950e6fec64bed6318,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x14032d6dd80611857838,0x210010001111,[.raw 2 0x3df7f55 14 0x1360203040134012f012c020c08]⟩,⟨2,0xc68d583f06651abf2ea,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x2401d3ced1135081ed2,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x129ebc9b5372321323b4,0x210010000111,[.raw 2 0x3df7fd5 19 0x1360205340531052f02190212041102100f0f]⟩,⟨2,0x6555335ec412602fe08,0x110020000111,[.raw 2 0x35fffd5 23 0x13602643201af31072708266e1946186e17281404a611]⟩,⟨2,0x1b07f795ab91bf1f5980,0x110101021000,[.raw 2 0x35ddf7f 21 0x131020f35052c1422081a081906180215060e2811]⟩,⟨2,0x295069080c34be6e401c,0x120101011000,[.raw 2 0x37ddd7f 19 0x131020535052b1422021802160415020e140f]⟩,⟨2,0x4fd6bdb66b2ee3bb28e,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053605350a31142204200218021602111411]⟩,⟨2,0x668473ac3681e3fccb4,0x110021000111,[.raw 2 0x35fdfd5 23 0x12d0205360f340f2f052e14240a23021908180a031413]⟩,⟨2,0x2e3e7f0b7ff01f2faf4,0x1001010120111,[.raw 2 0x1f777d5 21 0xf35052c1422081a081906180215060e2811013102]⟩,⟨2,0x1d080e0eccd179c2034,0x1010010201111,[.raw 2 0x1df7f55 14 0x1300223020c060134012f012c06]⟩,⟨2,0x78b5bda815944a104cc,0x100120111100,[.raw 2 0x37df55f 28 0x1af367d3232314b2c0328022701962332220a1e641801c815012b02]⟩,⟨2,0x5185a943d4abcc258b2,0x110010001112,[.raw 2 0x35f7f57 12 0x136020304012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13769.length) := [(0x3882a1cab9b6bfb7a000,1,18),(0x42e73fd60047a4ad9e0,2,39),(0x8c605523b3bf10ec46c,12,14),(0x2cc701bea370e7e843b0,12,17),(0x3efc219dc7869445abaa,13,50),(0x101e1129bb4a1fd8008a,14,52),(0x920f487892609b3fab6,15,48),(0x22a31e67b8e353232018,15,49),(0x6ceece6e6f8fbe0c692,15,50),(0x25798dfa3beeda2e5244,15,54),(0x78b068d751b331d1836,16,47),(0xe7692b87e2a3f3a76ec,17,17),(0xfdb4c68340880365a68,17,19),(0x3303aba3cd2a24cdfdc,17,39),(0xd81f13cfbf36bd2790,17,44),(0x2c03b67870473cff1d4,18,34),(0x241e7def2a7bd3653500,18,35),(0x107575adf493497315ca,18,47),(0x46e20972a731c2e84eba,18,53),(0x8d8e88fcd2a932df70,19,44),(0xa3ef402a80aca819be4,20,31),(0xf160d1aea36663a306c,20,36),(0x130918796df1adbbab60,20,44),(0x1ddded1d41c50bc09942,20,49),(0xeb68a2d6c237be7d17d0,21,36),(0x692ddeba26abac3ab66a,21,52),(0x5093c884b41c12c8edf8,22,34),(0x42d155ba37a66cf876a,22,39),(0x20e13982fad1f0daeabe,22,47),(0x913ad6b87d51a6ef8be,23,43),(0xb944510bfb420559a7c,24,24),(0x1ee8bff747ca22b6b730,24,26),(0xf6dcbf04ecca7624728,24,30),(0xb7621dbe4f6c7ab864c,24,33),(0x21774ec84c22bcedaee,24,39),(0x1e83abeefd4900cfe06c,24,48),(0x3f2248261a169a8da6d6,24,50),(0xa3390a972c5e4611586,24,52),(0x937db732bdc6aebf030,24,54),(0x4f7bc80f6e95b1c6ab8,25,25),(0xa6ad8a9f6f8bccfb856,25,43),(0x137e86157ecdd73eb114,25,44),(0xf3910fbee68676e35da,25,47),(0xeec5790780c94cb9912,25,48),(0x71c394619f946d04a66,25,50),(0xbbb0e809dac27509e54,26,46),(0x49787f3d8bcd5ef7d60a,26,54),(0xabfc554ff9398bcbe9c,28,35),(0x192ba764d43fa5fe5c36,28,49),(0xcb657ac3bc4b5e47e0c,29,35),(0x13c73b3fd39df4c304ea,30,47),(0x6fdbf1d5de4f5e2c6650,31,34),(0x10abfb14fe413cd112ec,31,52),(0x519f2df9aaeb6debbaa6,31,54),(0x1070a78a8c55c419a92,32,47),(0xee3d4bbb6e6550095cc,32,49),(0x715843da3d93614bb7b0,33,36),(0x3c43810ddb310fd1ef0,33,49),(0x409c1b18d8871adb16ec,33,52),(0x23e951587ba69ea41452,33,54),(0x6217b413549cc128322,35,42),(0x26432f0d4ea0de92cc5,38,49),(0x38b7c6f0c10f5e96e16,38,54),(0x35cae6eb5d80f444b10,39,44),(0x9a5c2c890ecdbf76f50,39,53),(0x66bab6b4a4c79dcdb0e,39,54),(0x3e9694d44e6863a7bef,40,47),(0x258a7c11292d87d2f8f,40,48),(0x23f80c7ff195c6cdf2d,40,49),(0x37d1aec4cfa6a000625,41,48),(0x2c7edc2db87480e3140,41,50),(0xda6e0d7359a6b6fa9e9,42,43),(0x3c52d7e4f3e977e23fb,42,47),(0x9ad4fa2ceae7eac32ad1,44,44),(0x187a9f27489cb9c3237b,48,49),(0x44cf65dc019ff529ef09,49,49),(0xae1ea8962b878ded1358,50,53)]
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
theorem conclusion : AffineWireTree.Solves t13769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13769

namespace W113Vega13.C00.N13772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x31282ca979133df3dbd0,0x110201000111,[.raw 2 0x35fdfd5 30 0x13702693869343c3246312330018c2f0228181901841812170a1402ed17]⟩,⟨2,0xb7c986f33622f6185c0,0x1001210111000,[.raw 2 0x1f7757f 30 0x693869343c3246312330018c2f0228181901841812170a1402ed17013702]⟩,⟨2,0x3704fafbc0e6bcd96a4c,0x120101011000,[.raw 2 0x37ddd7f 19 0x131020535052b1422021802160415020e140f]⟩,⟨2,0x2c59bfe7abd6dc8b93f8,0x110101021000,[.raw 2 0x35ddf7f 21 0x131020f35052c1422081a081906180215060e2811]⟩,⟨2,0x145f703a0dd6c583d5a0,0x110021000111,[.raw 2 0x35fdfd5 30 0x12d02693869343c3246312330018c2f0228181901841812170a1402ed17]⟩,⟨2,0x173767a1e830d5d55818,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013602]⟩,⟨2,0x25582b1cf9cdf5ff1528,0x1001120111000,[.raw 2 0x1f5f57f 30 0x693869343c3246312330018c2f0228181901841812170a1402ed17012d02]⟩,⟨2,0x8e84bbef95e0e5bb694,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0xdb51667c24e19273dcc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x76c18e7d7ddcd394778,0x1021010100111,[.raw 2 0x1f777d5 19 0x535052b1422021802160415020e140f013102]⟩,⟨2,0x7255f91998a79b0cc04,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x4c7a2cd53589e64074c,0x1011010201011,[.raw 2 0x1d77f75 27 0x14380f340a320a310530142f052b021c0219041716163717012c02]⟩,⟨2,0xd3690b060d9817a2a70,0x101101210000,[.raw 2 0x375ddff 14 0x134012f012c0601300223020c06]⟩,⟨2,0x83bc0b195a8664d68d4,0x1001200111001,[.raw 2 0x1f7f57d 12 0x12f0201340130012c020c08]⟩,⟨2,0xbb8b7f17b876ca2a724,0x1010010201111,[.raw 2 0x1df7f55 14 0x1300223020c060134012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13772.length) := [(0x2cc57b62ea8072a0f9404,3,53),(0x4d58c2749348af48720,11,22),(0x35fed799dc8fc8aaa408,13,50),(0x515de8f0bb04725da1c,14,14),(0x13269b28a9ab605e0a78,14,26),(0x43ec16dea7cb0213e88c,14,52),(0x27250d5f3ee0e4b18340,14,56),(0x1081920bc61817a930f0,16,22),(0xdb917c8158d51b44c78,16,35),(0xa3dfbd82ec32137c8ec,17,17),(0x37573ce57c9921e695f8,17,26),(0x50a90b2c0daf3bbf3140,17,53),(0x33383a57aa00a270caac,17,56),(0x231f85a1d9888d44f9e0,18,35),(0x370528c615869c7794cc,18,43),(0x23bba8e5865521f0fa7c,18,47),(0x6446721c9c59cf839038,21,47),(0xc10d1e35383820c6770,21,50),(0x906752a14525213c8bd4,21,52),(0x381874a65a37d366ca44,21,55),(0x7b024bdd7e6b288148c8,22,56),(0x2e111a8935f86494bdec,23,52),(0x2b90267b366c90966b7c,23,56),(0x3cb51d72a41b971254a0,24,24),(0x2e9cb03daac33f9b788,24,35),(0x5c986bdc4acc7a83de9c,24,49),(0x29fecd847c56d0eaeafc,24,52),(0x304a65772813b9106e1c,24,56),(0x882325a67ea2b000c2d0,25,36),(0x59cb3cc6259d4cc76370,25,47),(0x14e8d73aa458d4a7fbd0,25,50),(0x198d8385bdc775e0dbac,25,52),(0x7523b564a9d99ba4e30,26,50),(0xceb41dce7d1ef2f5160,26,53),(0xbff5b503a9119d95378,28,49),(0x41776999342a0e0e7d60,29,44),(0x33d0a26d5978f8404de8,29,49),(0xcd9a3b97b800afc17c0,29,50),(0x10f449afe23fe75b1d70,31,34),(0x4846a70faa73f5a5b1b8,31,47),(0x61ca031483da5d363ba8,31,56),(0x1d1388d3319533bbea14,32,47),(0x699aba9d356e0ee593f0,32,48),(0x7328f1a74d3cb164885c,32,49),(0x153a6ee33f7b100e79ac,32,56),(0x79ead978c4779c689cc,33,50),(0x58e4420c8249f851de20,33,56),(0x57db9ea39af954d978c,35,39),(0xd70a7ab181357073d9c,35,42),(0xad880d4f843ba4635104,35,50),(0x2fc39ed997b75a07be8,36,40),(0x387e24fc8f1243ada80,36,42),(0x218966726ec45261aae,38,52),(0x5cdf21c76cb76a965e2,38,56),(0x7cbbba84eac083db618,39,44),(0x1b0c6f3824f43ceff80,39,47),(0x53c5fa587a674896d8e,39,49),(0x5ce56ffc7d33d360b98,39,53),(0xb3269b5ca8b727b8568,40,47),(0x79f09cf2d86bf9dcb9c,40,49),(0xcf6d62f5da0dfdc958,41,49),(0x209c5ab2be8e4f4c2b4,42,43),(0x37035a9deb67cc31130,42,55),(0x31c9a6066475205985c5,43,43),(0xc91cf5dfbc6510ded5bc,44,44),(0x95d81ac2ba54af01d808,44,52),(0x3868e49565877d0fb3d0,44,54),(0xea5fe96e55dbfdc3948,45,48),(0xdd46d96f9fb81a3cb006,45,51),(0x5febd20570f1c32517f2,46,50),(0xf8738fb7fd4d62d1f5e,46,52),(0xf8738fb7fd4d62d1f5e,46,56),(0xe6465ed9318c9571332a,48,48),(0x474d4cc4b9dc417c90c0,49,49),(0x107d9f51de08117a8ef4e,50,53),(0x3b1eba2da39a491e86f1,54,54),(0x3f98e73f761b82e92f74,55,55)]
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
theorem conclusion : AffineWireTree.Solves t13772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13772

namespace W113Vega13.C00.N13773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,42261,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,89930,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3d7e2,0x120101011000,[.raw 2 0x37ddd7f 19 0x131020535052b1422021802160415020e140f]⟩,⟨2,0x23aa8,0x110101021000,[.raw 2 0x35ddf7f 21 0x131020f35052c1422081a081906180215060e2811]⟩,⟨2,0x3eaa8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013602]⟩,⟨2,0x26bd4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,54491,0x1010010201111,[.raw 2 0x1df7f55 14 0x1300223020c060134012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13773.length) := [(5706,0,0),(12939,0,1),(13883,0,2),(13699,0,3),(13030,0,4),(14047,0,5),(12896,0,6),(12218,0,7),(13754,0,8),(12087,0,9),(13801,0,10),(14297,0,11),(13150,0,12),(0x23eaf,0,52),(6488,1,1),(13648,1,2),(13336,1,3),(12867,1,4),(13320,1,5),(12807,1,6),(13243,1,7),(13301,1,8),(13018,1,9),(13544,1,10),(0x17030a,1,11),(13417,1,12),(0x44ef9,1,50),(6228,2,2),(12552,2,3),(13283,2,4),(12889,2,5),(13866,2,6),(13159,2,7),(13242,2,8),(14487,2,9),(11806,2,10),(12365,2,11),(14734,2,12),(6230,3,3),(13917,3,4),(13084,3,5),(14007,3,6),(12999,3,7),(12851,3,8),(13262,3,9),(12344,3,10),(13627,3,11),(11692,3,12),(0x779447,3,34),(0x103a87,3,53),(6410,4,4),(12986,4,5),(12705,4,6),(13318,4,7),(13124,4,8),(12943,4,9),(14127,4,10),(13193,4,11),(13027,4,12),(6195,5,5),(13212,5,6),(13868,5,7),(13070,5,8),(13195,5,9),(13448,5,10),(12586,5,11),(13178,5,12),(5925,6,6),(13915,6,7),(13207,6,8),(12550,6,9),(14389,6,10),(12799,6,11),(13070,6,12),(5926,7,7),(13390,7,8),(13593,7,9),(12387,7,10),(13931,7,11),(14057,7,12),(6283,8,8),(13755,8,9),(12920,8,10),(13007,8,11),(13377,8,12),(5610,9,9),(14361,9,10),(13745,9,11),(11888,9,12),(5636,10,10),(13313,10,11),(13179,10,12),(0x383378,10,36),(6062,11,11),(13203,11,12),(8611,11,25),(0x217b14,11,43),(0x50a19,11,48),(0xed4d2,11,53),(5953,12,12),(0x2981f,12,24),(0x1a27d3,12,34),(0xb6345,12,47),(0x41a53,12,48),(0xbe3b5,12,52),(0x2a1e9,14,48),(78829,15,52),(37798,16,48),(0x484e7,18,53),(17113,21,36),(0x2aef7,21,52),(0x9c86b,22,36),(0xb21ef,24,34),(0x1efd6,24,36),(0x8a1b7,24,50),(0x4c362,24,52),(0x216d1,24,53),(0x20f0a,24,55),(0xe6873,25,36),(2484,25,47),(16665,25,49),(0x35ffd,25,50),(10568,25,52),(60738,29,49),(0x708e6,31,34),(0x90c83,31,53),(0x7f721,34,36),(73486,34,39),(0x61a28,34,46),(0xd953b,34,50),(0xc54ae,34,56),(0x1963c1,35,36),(0x461e26,35,47),(0x3429fb,35,52),(0xf3d7a,35,53),(0x8edfc,35,55),(0x184d68,36,43),(0xce454,36,48),(0x83c1b,36,51),(0x4cccc,36,52),(0x3b12f,36,53),(0x1a8fe2,36,56),(84177,43,50),(0x12bb3d,43,52),(46165,44,44),(0x36d45,44,49),(0x5fe28,44,53),(68192,45,48),(0x1305da,45,52),(48930,45,53),(0x724a2,46,47),(0xa0b10,46,50),(0x5631e,47,50),(0x1d349,48,48),(0x19ead,48,52),(0xe89fe,49,49),(0x6a8f5,49,50),(0x2b343,49,54),(0xb6f83,50,53),(0xd3184,52,53),(0x11de31,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(201,![2,12,-18,-25,24,12,14,-5,7,1,-40,3,-17]),(134,![3,14,40,-38,-14,-3,2,18,-1,-3,-12,-10,23]),(912,![31,5,-40,-17,-16,13,10,-13,12,5,3,-9,14]),(23465,![0,1,2,-4,1,-1,3,0,-1,1,-4,1,3]),(869,![5,-13,-14,35,25,7,-23,2,-21,40,-24,-25,30]),(18620,![1,-3,0,-4,-2,1,1,0,3,-1,3,-3,-2]),(688,![32,-11,10,-21,-2,-4,-8,28,0,-5,2,-26,-40]),(66395,![1,1,4,2,-1,-4,-1,3,-3,0,1,-1,3]),(1925,![30,7,-22,-14,2,-3,16,-4,-18,40,-25,-10,19]),(0x18758,![3,1,0,0,-1,-2,-2,4,-1,-1,1,-2,-1]),(1380,![26,7,4,-1,-6,-24,-18,40,-7,-7,14,-24,-6]),(2275,![9,-6,-40,26,-2,-5,-1,-7,16,16,4,-19,23]),(610,![19,13,-15,-27,11,-24,40,-1,3,3,-25,-1,-3])]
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
theorem conclusion : AffineWireTree.Solves t13773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13773

namespace W113Vega13.C00.N13774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2720838151a5a40622,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1a604e08fa57929df50,0x120101011000,[.raw 2 0x37ddd7f 19 0x131020535052b1422021802160415020e140f]⟩,⟨2,0x714c77ce58ee3d659a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137021930052d192c012a0a240a1f021b0a0d3c11]⟩,⟨2,0x56875d14830760c6ec,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013602]⟩,⟨2,0x80f3fd0618dac9d346,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x9cedbb3b7c60c55780,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0xb4eb9442a362b7b126,0x1001120111000,[.raw 2 0x1f5f57f 30 0x1c3374634323219313230782f052901280327018c246218039f17012d02]⟩,⟨2,0x8d2bebd6995f6a1e4e,0x110101020011,[.raw 2 0x35ddff5 27 0xa3505320531052e052d052b1e241423081d021923150137020204]⟩,⟨2,0xc982e6830dd95f184,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0xbd094174b555cdbe,0x110121000111,[.raw 2 0x35ddfd5 21 0x1930052d192c012a0a240a1f021b0a0d3c11013702]⟩,⟨2,0x72bd80e3f98566ad6e,0x101101210000,[.raw 2 0x375ddff 14 0x134012f012c0601300223020c06]⟩,⟨2,0xac3cb39528d32619ac,0x1010010201111,[.raw 2 0x1df7f55 14 0x1300223020c060134012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13774.length) := [(0x10814c5b1f47856de32,0,52),(0x224af1c883d8bc5326,1,39),(0x1d3cb81bda84a3ce8da,1,46),(0x9650b6500d269ac1e9c,3,53),(0x47a8ff7394a3ba68488,11,55),(0x133cb6daf17ebcfc860,12,16),(0xaba94d986b65aa655c,12,19),(0x1b7d97a921965c8afc8,12,26),(0x1e182143d5a78f8154,12,39),(0x379771879a50c31a4ac,12,50),(0x7fd95d188dd3479dbc,14,14),(0xa6390339cfa5a1cdd6,14,45),(0x560749e9d2d5b7439e,15,49),(0xf2b76126ffee7ab978,16,35),(0x657e6ff7f4299282fe,16,46),(0x1929d140159548f3b0,16,55),(0x2087188417c89d11500,17,44),(0x188afcb4e6b8d8060a,17,55),(0x49ab5f274fbc8562ae,18,47),(0xb4edcf41a5a2467714,18,53),(0x23d634b1ac41bebf824,18,55),(0x1b829f9ac5f281e06e8,20,35),(0x1913bbd1f7a5a96d7a8,20,36),(0x2426e705c9fd6fb273c,21,36),(0x50a353db9ecdb5057e,21,50),(0x522ead24913dde08bc4,22,34),(0x1d76baa48d38c553880,23,36),(0xc05123bb1879bb3c62,23,52),(0xcc9dbe0b61eaa2b112,24,44),(0xac125b68fd1d5d59ce,24,49),(0x3a11476ce57151478cc,24,55),(0x259da3c1ca6423b2a82,25,47),(0xe0c0a7c4ff0df364b4,25,50),(0x9d871404a1c9091fb6,25,52),(0x1d7d5504f785da15f80,28,36),(0x16815dbd5aef7e90878,29,35),(0x26f2fd4f87e1536edc,29,36),(0xca5de9436b835eef4a,29,44),(0xd2db33f65ce5023c92,29,49),(0x12a2b5d308d8bd9b14,29,55),(0x439bd04afa47e7ad268,31,34),(0x3289d115dc7aa063d4,31,36),(0x1ba7f3711867b25db42,32,49),(0x1dfde226357123aec34,33,36),(0x54a567c0ee0ec868424,34,48),(0x923bc680259e897474,34,49),(0x29e2a4f2c00c931343a,34,54),(0x8f05e3bc3678d367e,35,39),(0x12dfafa246fbf0bb1e4,35,46),(0x85d7bccb8ae8cee21c6,35,47),(0xc89f4287926669fac0,35,50),(0x12047dd59d62406ce,36,40),(0x23418b0f76ea573698,36,42),(0x8d0dde49b9b2a1cf6a4,36,48),(0x23f109240c5246c3e1,39,53),(0x6afa914bb1e68b099,39,54),(0xc0cece79b8a6309da,41,49),(0x42a2cc4154bad0f82,42,43),(0x165e1de0b703d6726b,42,47),(0x14f1527960064989a1d,43,43),(0x1446599c74f50624afc,43,51),(0x38d14e6431df9a8bc5f,43,52),(0x4fb485a55d7299d0d84,44,44),(0x4b1cfe69d251995fa9a,44,47),(0x22d7a15787222af1dd5,44,50),(0x8f7113ac28a6a8c2dac,44,52),(0xf834ade9bbb36f0d18,45,47),(0x110a6ff5e400d018a39,45,48),(0x187c286fdbfce53918a,45,51),(0x2e29d64515be5076420,45,52),(0x491c8eebc51a6d7c78b,46,47),(0x6714c250208c7ead485,46,50),(0x3832eb38c800817a8a9,46,55),(0x13fdc7587394bb4cc8a,48,48),(0x2db88bdc226049fc8a9,48,49),(0x29067bb9e261f3d681b,49,53),(0x38dc124c2dcd29a5a9f,49,55),(0x7a9cde4a43511df9c58,50,53),(0x77721da482c26595c76,50,55),(0x2322368d5cf59b0ef5f,53,55)]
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
theorem conclusion : AffineWireTree.Solves t13774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13774

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13774 : AffineWireTree.Solves t13774 goal := N13774.conclusion
theorem solve13773 : AffineWireTree.Solves t13773 goal := N13773.conclusion
theorem solve13772 : AffineWireTree.Solves t13772 goal := N13772.conclusion
theorem solve13771 : AffineWireTree.Solves t13771 goal := AffineWireTree.combine t13771 l13771 goal solve13772 solve13773
theorem solve13770 : AffineWireTree.Solves t13770 goal := AffineWireTree.combine t13770 l13770 goal solve13771 solve13774
theorem solve13769 : AffineWireTree.Solves t13769 goal := N13769.conclusion
theorem solve13768 : AffineWireTree.Solves t13768 goal := AffineWireTree.combine t13768 l13768 goal solve13769 solve13770
theorem solve13767 : AffineWireTree.Solves t13767 goal := N13767.conclusion
theorem solve13766 : AffineWireTree.Solves t13766 goal := N13766.conclusion
theorem solve13765 : AffineWireTree.Solves t13765 goal := AffineWireTree.combine t13765 l13765 goal solve13766 solve13767
theorem solve13764 : AffineWireTree.Solves t13764 goal := N13764.conclusion
theorem solve13763 : AffineWireTree.Solves t13763 goal := N13763.conclusion
theorem solve13762 : AffineWireTree.Solves t13762 goal := AffineWireTree.combine t13762 l13762 goal solve13763 solve13764
theorem solve13761 : AffineWireTree.Solves t13761 goal := N13761.conclusion
theorem solve13760 : AffineWireTree.Solves t13760 goal := AffineWireTree.combine t13760 l13760 goal solve13761 solve13762
theorem solve13759 : AffineWireTree.Solves t13759 goal := N13759.conclusion
theorem solve13758 : AffineWireTree.Solves t13758 goal := AffineWireTree.combine t13758 l13758 goal solve13759 solve13760
theorem solve13757 : AffineWireTree.Solves t13757 goal := AffineWireTree.combine t13757 l13757 goal solve13758 solve13765
theorem solve13756 : AffineWireTree.Solves t13756 goal := AffineWireTree.combine t13756 l13756 goal solve13757 solve13768
theorem solve13755 : AffineWireTree.Solves t13755 goal := N13755.conclusion
theorem solve13754 : AffineWireTree.Solves t13754 goal := N13754.conclusion
theorem solve13753 : AffineWireTree.Solves t13753 goal := AffineWireTree.combine t13753 l13753 goal solve13754 solve13755
theorem solve13752 : AffineWireTree.Solves t13752 goal := N13752.conclusion
theorem solve13751 : AffineWireTree.Solves t13751 goal := AffineWireTree.combine t13751 l13751 goal solve13752 solve13753
theorem solve13750 : AffineWireTree.Solves t13750 goal := N13750.conclusion
theorem solve13749 : AffineWireTree.Solves t13749 goal := N13749.conclusion
theorem solve13748 : AffineWireTree.Solves t13748 goal := AffineWireTree.combine t13748 l13748 goal solve13749 solve13750
theorem solve13747 : AffineWireTree.Solves t13747 goal := AffineWireTree.combine t13747 l13747 goal solve13748 solve13751
theorem solve13746 : AffineWireTree.Solves t13746 goal := N13746.conclusion
theorem solve13745 : AffineWireTree.Solves t13745 goal := N13745.conclusion
theorem solve13744 : AffineWireTree.Solves t13744 goal := N13744.conclusion
theorem solve13743 : AffineWireTree.Solves t13743 goal := AffineWireTree.combine t13743 l13743 goal solve13744 solve13745
theorem solve13742 : AffineWireTree.Solves t13742 goal := AffineWireTree.combine t13742 l13742 goal solve13743 solve13746
theorem solve13741 : AffineWireTree.Solves t13741 goal := AffineWireTree.combine t13741 l13741 goal solve13742 solve13747
theorem solve13740 : AffineWireTree.Solves t13740 goal := N13740.conclusion
theorem solve13739 : AffineWireTree.Solves t13739 goal := N13739.conclusion
theorem solve13738 : AffineWireTree.Solves t13738 goal := AffineWireTree.combine t13738 l13738 goal solve13739 solve13740
theorem solve13737 : AffineWireTree.Solves t13737 goal := N13737.conclusion
theorem solve13736 : AffineWireTree.Solves t13736 goal := N13736.conclusion
theorem solve13735 : AffineWireTree.Solves t13735 goal := N13735.conclusion
theorem solve13734 : AffineWireTree.Solves t13734 goal := N13734.conclusion
theorem solve13733 : AffineWireTree.Solves t13733 goal := N13733.conclusion
theorem solve13732 : AffineWireTree.Solves t13732 goal := AffineWireTree.combine t13732 l13732 goal solve13733 solve13734
theorem solve13731 : AffineWireTree.Solves t13731 goal := AffineWireTree.combine t13731 l13731 goal solve13732 solve13735
theorem solve13730 : AffineWireTree.Solves t13730 goal := N13730.conclusion
theorem solve13729 : AffineWireTree.Solves t13729 goal := AffineWireTree.combine t13729 l13729 goal solve13730 solve13731
theorem solve13728 : AffineWireTree.Solves t13728 goal := AffineWireTree.combine t13728 l13728 goal solve13729 solve13736
theorem solve13727 : AffineWireTree.Solves t13727 goal := AffineWireTree.combine t13727 l13727 goal solve13728 solve13737
theorem solve13726 : AffineWireTree.Solves t13726 goal := AffineWireTree.combine t13726 l13726 goal solve13727 solve13738
theorem solve13725 : AffineWireTree.Solves t13725 goal := N13725.conclusion
theorem solve13724 : AffineWireTree.Solves t13724 goal := N13724.conclusion
theorem solve13723 : AffineWireTree.Solves t13723 goal := N13723.conclusion
theorem solve13722 : AffineWireTree.Solves t13722 goal := AffineWireTree.combine t13722 l13722 goal solve13723 solve13724
theorem solve13721 : AffineWireTree.Solves t13721 goal := N13721.conclusion
theorem solve13720 : AffineWireTree.Solves t13720 goal := AffineWireTree.combine t13720 l13720 goal solve13721 solve13722
theorem solve13719 : AffineWireTree.Solves t13719 goal := AffineWireTree.combine t13719 l13719 goal solve13720 solve13725
theorem solve13718 : AffineWireTree.Solves t13718 goal := AffineWireTree.combine t13718 l13718 goal solve13719 solve13726
theorem solve13717 : AffineWireTree.Solves t13717 goal := AffineWireTree.combine t13717 l13717 goal solve13718 solve13741
theorem solve13716 : AffineWireTree.Solves t13716 goal := N13716.conclusion
theorem solve13715 : AffineWireTree.Solves t13715 goal := N13715.conclusion
theorem solve13714 : AffineWireTree.Solves t13714 goal := AffineWireTree.combine t13714 l13714 goal solve13715 solve13716
theorem solve13713 : AffineWireTree.Solves t13713 goal := N13713.conclusion
theorem solve13712 : AffineWireTree.Solves t13712 goal := AffineWireTree.combine t13712 l13712 goal solve13713 solve13714
theorem solve13711 : AffineWireTree.Solves t13711 goal := AffineWireTree.combine t13711 l13711 goal solve13712 solve13717
theorem solve13710 : AffineWireTree.Solves t13710 goal := AffineWireTree.combine t13710 l13710 goal solve13711 solve13756
theorem solve13709 : AffineWireTree.Solves t13709 goal := N13709.conclusion
theorem solve13708 : AffineWireTree.Solves t13708 goal := N13708.conclusion
theorem solve13707 : AffineWireTree.Solves t13707 goal := AffineWireTree.combine t13707 l13707 goal solve13708 solve13709
theorem solve13706 : AffineWireTree.Solves t13706 goal := N13706.conclusion
theorem solve13705 : AffineWireTree.Solves t13705 goal := AffineWireTree.combine t13705 l13705 goal solve13706 solve13707
theorem solve13704 : AffineWireTree.Solves t13704 goal := N13704.conclusion
theorem solve13703 : AffineWireTree.Solves t13703 goal := AffineWireTree.combine t13703 l13703 goal solve13704 solve13705
theorem solve13702 : AffineWireTree.Solves t13702 goal := AffineWireTree.combine t13702 l13702 goal solve13703 solve13710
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v12107 : Valid t12107 x := by
      refine push_valid 38 t12106 ⟨l12106, false⟩ x v12106 ?_
      change 0 ≤ evalLinear l12106 x
      rw [e12106]
      exact hpos 1423 (by decide)
    have e12107 : evalLinear l12107 x = signedMass w 4775 := eval_mask w 4775 l12107 (by decide +kernel)
    have v13701 : Valid t13701 x := by
      refine push_valid 38 t12107 ⟨negLinear l12107, true⟩ x v12107 ?_
      change 0 < evalLinear (negLinear l12107) x
      rw [evalLinear_neg, e12107]
      exact neg_pos.mpr (hneg 4775 (by decide))
    have e13701 : evalLinear l13701 x = signedMass w 2395 := eval_mask w 2395 l13701 (by decide +kernel)
    have v13702 : Valid t13702 x := by
      refine push_valid 38 t13701 ⟨l13701, false⟩ x v13701 ?_
      change 0 ≤ evalLinear l13701 x
      rw [e13701]
      exact hpos 2395 (by decide)
    exact solve13702 x (fun j => hw.nonneg _) (weights_mass w hw) v13702
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
