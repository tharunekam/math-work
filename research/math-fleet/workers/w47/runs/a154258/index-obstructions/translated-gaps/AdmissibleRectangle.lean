module
public import FibonacciRectangle

@[expose] public section
namespace A154258.Gaps

theorem fib_parity_three (n : Nat) : Nat.fib (n+3)%2=Nat.fib n%2 := by
  have one : Nat.fib (n+3)=Nat.fib (n+1)+Nat.fib (n+2) := Nat.fib_add_two
  have two : Nat.fib (n+2)=Nat.fib n+Nat.fib (n+1) := Nat.fib_add_two
  omega

theorem fib_phase_parity (r i : Nat) : Nat.fib (r+6*i)%2=Nat.fib r%2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    change Nat.fib (((r+6*i)+3)+3)%2=_
    rw [fib_parity_three,fib_parity_three,ih]

theorem fib_mod_six {s t : Nat} (eq : s%6=t%6) : Nat.fib s%2=Nat.fib t%2 := by
  have h (n : Nat) : Nat.fib n%2=Nat.fib (n%6)%2 := by
    simpa only [Nat.mod_add_div] using fib_phase_parity (n%6) (n/6)
  exact (h s).trans ((congrArg (fun a => Nat.fib a%2) eq).trans (h t).symm)

def Eligible (e s t : Nat) : Prop :=
  1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
  (1+(Nat.fib s+(Nat.fib t)^2))%2=e

theorem eligible_congr {e s t u v : Nat} (start : Eligible e u v)
    (hs : 1 < s) (ht : 1 < t) (su : s%6=u%6) (tv : t%6=v%6) : Eligible e s t := by
  obtain ⟨_,_,odd,phase⟩ := start
  have es : Nat.fib s ≡ Nat.fib u [MOD 2] := fib_mod_six su
  have et : Nat.fib t ≡ Nat.fib v [MOD 2] := fib_mod_six tv
  have smod := fib_mod_six su
  have tmod := fib_mod_six tv
  have newOdd : Odd (Nat.fib s) ∨ Odd (Nat.fib t) := by
    simpa only [Nat.odd_iff,smod,tmod] using odd
  have same : (1+(Nat.fib s+(Nat.fib t)^2))%2 = (1+(Nat.fib u+(Nat.fib v)^2))%2 :=
    (Nat.ModEq.refl 1).add (es.add (et.pow 2))
  exact ⟨hs,ht,newOdd,same.trans phase⟩

/-- A finite translated square recognizes any finite prime assignment that
misses an eligible shift in the original A154258 parity domain. -/
theorem eligible_escape_iff_box (e : Nat) (ps : List Forbidden) (a b : Nat)
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (∃ s t, Eligible e s t ∧ ∀ p ∈ ps, p.avoids s t) ↔
    ∃ s t, a ≤ s ∧ s < a+6*3^ps.length ∧ b ≤ t ∧ t < b+6*3^ps.length ∧
      Eligible e s t ∧ ∀ p ∈ ps, p.avoids s t := by
  constructor
  · rintro ⟨u,v,eligible,seed⟩
    obtain ⟨s,ls,us,t,lt,ut,su,tv,free⟩ := fibonacci_rectangle ps u v seed a b
    exact ⟨s,t,ls,us,lt,ut,eligible_congr eligible (by omega) (by omega) su tv,free⟩
  · rintro ⟨s,t,_,_,_,_,e',free⟩
    exact ⟨s,t,e',free⟩

end A154258.Gaps
#print axioms A154258.Gaps.eligible_escape_iff_box
