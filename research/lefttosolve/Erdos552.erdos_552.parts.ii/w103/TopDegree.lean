import Std

namespace Erdos552.TopDegree

/-- Sum over the indices strictly below n. -/
def total {α : Type} [Add α] [OfNat α 0] : Nat → (Nat → α) → α
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem sum_mono (n : Nat) (f g : Nat → Int)
    (h : ∀ i < n, f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    have hi := ih (fun i hi => h i (by omega))
    have ht := h n (by omega)
    omega

private theorem sum_add (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih]; omega

private theorem sum_const (n : Nat) (c : Int) : total n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.add_mul]

private theorem sum_smul (n : Nat) (a : Int) (f : Nat → Int) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.mul_add]

private theorem transpose (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp only [total]; rw [sum_const]; simp
  | succ n ih =>
    simp only [total]
    rw [sum_add, ← ih]

/-- Number of unordered pairs of incident rows in a single column. -/
def overlaps (n : Nat) (f : Nat → Int) : Int :=
  total n (fun j => f j * total j f)

private theorem column_bound (n : Nat) (f : Nat → Int)
    (bits : ∀ i < n, f i = 0 ∨ f i = 1) :
    total n f ≤ 1 + overlaps n f := by
  have exactCount : 2 * overlaps n f = total n f * (total n f - 1) := by
    induction n with
    | zero => simp [overlaps,total]
    | succ n ih =>
      change 2 * (overlaps n f + f n * total n f) =
        (total n f + f n) * (total n f + f n - 1)
      have ih' := ih (fun i hi => bits i (by omega))
      rcases bits n (by omega) with h | h <;> rw [h] <;> grind
  by_cases small : total n f ≤ 1
  · have h := Int.mul_nonneg_of_nonpos_of_nonpos (show total n f - 1 ≤ 0 by omega)
      (show total n f - 2 ≤ 0 by omega)
    grind
  · have h := Int.mul_nonneg (show 0 ≤ total n f - 1 by omega)
      (show 0 ≤ total n f - 2 by omega)
    grind

private theorem pair_total (t : Nat) :
    2 * total t (fun j => (j:Int)) = (t:Int) * (t-1) := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    simp only [total, Int.natCast_succ, Int.mul_add]
    grind

private theorem overlap_sum_bound (t l : Nat) (B : Nat → Nat → Int)
    (pairs : ∀ i j, i < j → j < t → total l (fun y => B j y * B i y) ≤ 1) :
    total l (fun y => overlaps t (fun i => B i y)) ≤ total t (fun j => (j:Int)) := by
  unfold overlaps
  rw [transpose]
  apply sum_mono
  intro j hj
  simp only [← sum_smul]
  rw [transpose]
  have hh := sum_mono j (fun i => total l (fun y => B j y * B i y)) (fun _ => 1)
    (fun i hi => pairs i j hi hj)
  rw [sum_const] at hh
  simpa using hh

/-- Two-sided integer incidence bound with the actual number of incidences. -/
theorem incidence_bound (t l : Nat) (B : Nat → Nat → Int)
    (bits : ∀ i < t, ∀ y < l, B i y = 0 ∨ B i y = 1)
    (pairs : ∀ i j, i < j → j < t → total l (fun y => B j y * B i y) ≤ 1) :
    2 * total t (fun i => total l (B i)) ≤ 2*l + (t:Int)*(t-1) := by
  have cols := sum_mono l (fun y => total t (fun i => B i y))
    (fun y => 1 + overlaps t (fun i => B i y))
    (fun y hy => column_bound t _ (fun i hi => bits i hi y hy))
  rw [sum_add, sum_const] at cols
  rw [transpose]
  have double := overlap_sum_bound t l B pairs
  have ht := pair_total t
  grind

/-- L and M encode adjacency of the top-degree vertices to the low and neutral
degree classes. At a row with only q low neighbours, the remaining two
neighbours are neutral by the local two-path budget. The surplus S is the
total degree minus q times the number of vertices. -/
theorem exceptional_class_gap (q S : Int) (t l z : Nat)
    (L M : Nat → Nat → Int)
    (lowBits : ∀ i < t, ∀ y < l, L i y = 0 ∨ L i y = 1)
    (neutralBits : ∀ i < t, ∀ y < z, M i y = 0 ∨ M i y = 1)
    (lowPairs : ∀ i j, i < j → j < t → total l (fun y => L j y * L i y) ≤ 1)
    (neutralPairs : ∀ a b, a < b → b < z → total t (fun i => M i b * M i a) ≤ 1)
    (rowMinimum : ∀ i < t, q ≤ total l (L i))
    (rowEquality : ∀ i < t, total l (L i) = q → total z (M i) = 2)
    (histogram : S + z + 2*l = q*q - 1 + t) :
    let h := q - t
    let k := h*h - 1 - S
    (z:Int) ≤ k ∧ 2*(t:Int) ≤ k*(k-1) := by
  let exc := fun i => total l (L i) - q
  let E := total t exc
  have nonneg : 0 ≤ E := by
    have hh := sum_mono t (fun _ => 0) exc (by intro i hi; exact Int.sub_nonneg.mpr (rowMinimum i hi))
    simpa [E, sum_const] using hh
  have summ : total t (fun i => total l (L i)) = t*q + E := by
    have hfun : (fun i => total l (L i)) = (fun i => q + exc i) := by
      funext i
      dsimp [exc]
      omega
    rw [hfun,sum_add,sum_const]
  have primal := incidence_bound t l L lowBits lowPairs
  rw [summ] at primal
  have colpairs := overlap_sum_bound z t (fun y i => M i y) neutralPairs
  have perRow : ∀ i < t, 1 ≤ exc i + overlaps z (M i) := by
    intro i hi
    have he := rowMinimum i hi
    have hc := column_bound z (M i) (neutralBits i hi)
    by_cases eq : total l (L i) = q
    · have hm := rowEquality i hi eq
      dsimp [exc]
      omega
    · have hp : 0 ≤ overlaps z (M i) := by
        have hh := sum_mono z (fun _ => 0) (fun j => M i j * total j (M i)) (by
          intro j hj
          have hn := sum_mono j (fun _ => 0) (M i) (by
            intro v hv
            rcases neutralBits i hi v (by omega) with h | h <;> omega)
          rw [sum_const] at hn; simp only [Int.mul_zero] at hn
          rcases neutralBits i hi j hj with h | h <;> simp [h, hn])
        simpa [overlaps, sum_const] using hh
      dsimp [exc]
      omega
  have dual := sum_mono t (fun _ => 1) (fun i => exc i + overlaps z (M i)) perRow
  rw [sum_const, sum_add] at dual
  change total t (fun i => overlaps z (M i)) ≤ _ at colpairs
  have tri := pair_total z
  change _ ≤ E + _ at dual
  have combined : 2*(t:Int) ≤ 2*E + (z:Int)*(z-1) := by omega
  dsimp
  let k := (q-(t:Int))*(q-t) - 1 - S
  have hk : (z:Int) + 2*E ≤ k := by dsimp [k]; grind
  have hzz : (0:Int) ≤ z := by omega
  have kbound : (z:Int) ≤ k := by omega
  refine ⟨kbound, ?_⟩
  change 2*(t:Int) ≤ k*(k-1)
  by_cases hE : E = 0
  · by_cases hz : (z:Int) = 0
    · have hn : 0 ≤ k*(k-1) := by
        by_cases h0 : k = 0
        · simp [h0]
        · exact Int.mul_nonneg (by omega) (by omega)
      grind
    · have hm := Int.mul_nonneg (show 0 ≤ k-z by omega) (show 0 ≤ k+z-1 by omega)
      grind
  · have hm := Int.mul_nonneg (show 0 ≤ k-((z:Int)+2*E) by omega)
      (show 0 ≤ k+((z:Int)+2*E)-1 by omega)
    have hn := Int.mul_nonneg nonneg (show 0 ≤ (z:Int)+E-1 by omega)
    grind

#print axioms incidence_bound
#print axioms exceptional_class_gap

end Erdos552.TopDegree
