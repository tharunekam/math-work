prelude
import CoreWindowCharging

namespace Rule30WindowSum

def doubled (P : Nat → Bool) (i : Nat) : Bool := decide (i%2=0) && P (i/2)

private theorem double_count (P : Nat → Bool) (n : Nat) :
    total (fun t=>if doubled P t then 1 else 0) (2*n)=total (fun t=>if P t then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,total,total,ih,total]
    simp [doubled,show 2*n%2=0 by omega,show 2*n/2=n by omega,
      show (2*n+1)%2=1 by omega]

/-- Marking every other integer removes the separation restriction while
preserving the sharp width as the covering multiplicity. -/
theorem forward (P E : Nat → Bool) (n m k : Nat)
    (cover : ∀ t, t<n → P t=true → ∃ s, s<m ∧ E s=true ∧ t≤s ∧ s<t+k) :
    total (fun t=>if P t then 1 else 0) n≤k*total (fun s=>if E s then 1 else 0) m := by
  have cov (i : Nat) (hi : i<2*n) (p : doubled P i=true) :
      ∃ j, j<2*m ∧ doubled E j=true ∧ i≤j ∧ j<i+2*k := by
    obtain ⟨par,mark⟩ : i%2=0 ∧ P (i/2)=true := by simpa [doubled] using p
    obtain ⟨s,hm,ev,lo,up⟩:=cover (i/2) (by omega) mark
    have parS : 2*s%2=0 := by omega
    have half : 2*s/2=s := by omega
    have ex : doubled E (2*s)=true := by simpa [doubled,parS,half] using ev
    exact ⟨2*s,by omega,ex,by omega,by omega⟩
  have sep (i : Nat) (_ : i+1<2*n) (p : doubled P i=true) : doubled P (i+1)=false := by
    obtain ⟨par,_⟩ : i%2=0 ∧ P (i/2)=true := by simpa [doubled] using p
    simp [doubled,show (i+1)%2=1 by omega]
  have h:=separated_forward (doubled P) (doubled E) (2*n) (2*m) k cov sep
  simpa only [double_count] using h

end Rule30WindowSum
#print axioms Rule30WindowSum.forward
