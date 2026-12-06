module
prelude
public import QuartetCore
public import Init.Data.Nat.Lemmas
public import Init.Omega
import Init.ByCases
@[expose] public section
namespace SunA154258.QuartetCore
open SunA154258.HardRectangle

private theorem step_le (i : Nat) : fastFib i ≤ fastFib (i+1) := by
  cases i with
  | zero => decide
  | succ i => change fastFib (i+1) ≤ fastFib i + fastFib (i+1); omega

private theorem mono {i j : Nat} (h : i ≤ j) : fastFib i ≤ fastFib j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (step_le _)

private theorem positive {i : Nat} (h : 0 < i) : 0 < fastFib i := by
  exact mono (show 1 ≤ i by omega)

private theorem strict_index {i j : Nat} (hi : 2 ≤ i) (h : i < j) : fastFib i < fastFib j := by
  obtain ⟨v,hv⟩ : ∃ v, i = v+2 := ⟨i-2,by omega⟩
  have pos := positive (show 0 < v+1 by omega)
  have st : fastFib (v+2) < fastFib (v+3) := by
    change fastFib (v+2) < fastFib (v+1) + fastFib (v+2)
    omega
  rw [hv]
  exact Nat.lt_of_lt_of_le st (mono (show v+3 ≤ j by omega))

private theorem unique_index {i j : Nat} (hi : 2≤i) (hj : 2≤j)
    (he : fastFib i = fastFib j) : i=j := by
  by_cases h : i<j
  · have lt := strict_index hi h; omega
  · by_cases h' : j<i
    · have lt := strict_index hj h'; omega
    · omega

theorem gap_strict {r s t : Nat} (hs : s ≤ 2*r+7) (ht : t ≤ r+4) :
    fastFib s + fastFib t * fastFib t < fastFib (r+5)*fastFib (r+5) := by
  have l := Nat.add_le_add (mono hs) (Nat.mul_le_mul (mono ht) (mono ht))
  have g := lower_gap r
  have p := Nat.mul_pos (positive (show 0<r+4 by omega)) (positive (show 0<r+1 by omega))
  omega

theorem first_unique {r s t : Nat} (hs : 2≤s) (ht : 2≤t) (hsK : s≤2*r+8)
    (eq : fastFib s + fastFib t*fastFib t = fastFib (r+5)*fastFib (r+5)) :
    s=2*r+8 ∧ t=r+3 := by
  have tK : t ≤ r+4 := by
    by_cases yes : t≤r+4
    · exact yes
    · have c := mono (show r+5≤t by omega)
      have sq := Nat.mul_le_mul c c
      have pos := positive (show 0<s by omega)
      omega
  have si : s=2*r+8 := by
    by_cases yes : s≤2*r+7
    · have bad := gap_strict yes tK; omega
    · omega
  have split := square_split r
  rw [si] at eq
  have sq : fastFib t*fastFib t = fastFib (r+3)*fastFib (r+3) := by omega
  exact ⟨si,unique_index ht (by omega) (Nat.mul_self_inj.mp sq)⟩

theorem next_unique {r s t u : Nat} (hs : 2≤s) (hu : 2≤u) (hsK : s≤r+5) (htK : t≤r+5)
    (eq : fastFib s+fastFib t*fastFib t = fastFib (r+5)*fastFib (r+5)+fastFib u) :
    s=u ∧ t=r+5 := by
  have ti : t=r+5 := by
    by_cases yes : t≤r+4
    · have bad := gap_strict (s := s) (show s≤2*r+7 by omega) yes
      omega
    · omega
  rw [ti] at eq
  exact ⟨unique_index hs hu (by omega),ti⟩

#print axioms first_unique
#print axioms next_unique
end SunA154258.QuartetCore
