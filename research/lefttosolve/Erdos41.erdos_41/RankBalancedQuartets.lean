module
prelude
public import PositiveGapGeometry

@[expose] public section
namespace Erdos41.RankBalancedQuartets

/-- Sum on the half-open consecutive rank interval [i,i+w). -/
def block (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => block f i w + f (i+w)

theorem join (f : Nat → Nat) (i m n : Nat) :
    block f i m + block f (i+m) n = block f i (m+n) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    change block f i m + (block f (i+m) n + f ((i+m)+n)) =
      block f i (m+n) + f (i+(m+n))
    rw [← Nat.add_assoc, ih, Nat.add_assoc i m n]

theorem width_exchange (f : Nat → Nat) (i m k : Nat) :
    block f i k + block f (i+k) m = block f i m + block f (i+m) k := by
  rw [join, join, Nat.add_comm k m]

def spans (f : Nat → Nat) (i k w : Nat) : Nat :=
  block (fun j => f (j+k)-f j) i w

theorem span_cancel (f : Nat → Nat) (mono : ∀ a b, a ≤ b → f a ≤ f b)
    (i k w : Nat) :
    spans f i k w + block f i w = block f (i+k) w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h := mono (i+w) (i+w+k) (by omega)
    unfold spans at *
    simp only [block] at *
    have reorder : i+k+w=i+w+k := by omega
    rw [reorder]
    omega

theorem block_cap (f : Nat → Nat) (i k C : Nat)
    (cap : ∀ j, i ≤ j → j < i+k → f j ≤ C) :
    block f i k ≤ k*C := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have h₁ := ih (fun j h₁ h₂ => cap j h₁ (by omega))
    have h₂ := cap (i+k) (by omega) (by omega)
    simp only [block, Nat.succ_mul]
    omega

/-- Rank-span variation, with the initial height subtracted even on moving windows. -/
theorem variation (f : Nat → Nat) (mono : ∀ a b, a ≤ b → f a ≤ f b)
    (i k w : Nat) :
    spans f i k w ≤ k * (f (i+w+k)-f i) := by
  let g (j : Nat) := f j - f i
  have gm : ∀ a b, a ≤ b → g a ≤ g b := by
    intro a b hab
    exact Nat.sub_le_sub_right (mono a b hab) _
  have same : ∀ n, spans f i k n = spans g i k n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold spans at *
      simp only [block, ih, g]
      have h := mono i (i+n) (by omega)
      have h' := mono (i+n) (i+n+k) (by omega)
      omega
  have exchange := width_exchange g i w k
  have cancel := span_cancel g gm i k w
  have cap := block_cap g (i+w) k (g (i+w+k))
    (fun j _ hj => gm j (i+w+k) (by omega))
  rw [same w]
  change spans g i k w ≤ k * g (i+w+k)
  omega

/-- If two separated gaps of the row differ by a directed old gap, they
would have to share an endpoint. The witnesses of the old gap may be anywhere. -/
theorem outside {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c e x y : Nat} (ha : P a) (hb : P b) (hc : P c) (he : P e)
    (hx : P x) (hy : P y) (ab : a<b) (bc : b<c) (ce : c<e) (xy : x<y) :
    b+c+x ≠ a+e+y ∧ a+e+x ≠ b+c+y := by
  constructor
  · intro h
    have conflict := PositiveGapGeometry.old_adjacent hP hb ha he hc hx hy
      (by omega) (by omega) (by omega) (by omega)
    omega
  · intro h
    have conflict := PositiveGapGeometry.old_adjacent hP hb ha he hc hy hx
      (by omega) (by omega) (by omega) (by omega)
    omega

theorem separated_record {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    (f : Nat → Nat) (strict : ∀ a b, a<b → f a < f b) (row : ∀ i, P (f i))
    {i j k : Nat} (hk : 0<k) (sep : i+k<j) :
    i+(j+k)=(i+k)+j ∧ f (i+k)+f j ≠ f i+f (j+k) ∧
    ∀ x y, P x → P y → x<y →
      f (i+k)+f j+x ≠ f i+f (j+k)+y ∧
      f i+f (j+k)+x ≠ f (i+k)+f j+y := by
  have ab := strict i (i+k) (by omega)
  have bc := strict (i+k) j sep
  have ce := strict j (j+k) (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · intro eq
    have pin := PositiveGapGeometry.gap_unique hP (row (i+k)) (row i)
      (row (j+k)) (row j) (by omega) (by omega)
    omega
  · intro x y hx hy xy
    exact outside hP (row i) (row (i+k)) (row j) (row (j+k)) hx hy ab bc ce xy

end Erdos41.RankBalancedQuartets
