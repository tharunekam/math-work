prelude
import Init.Omega
import Init.Data.Int.Pow

namespace Rule30PhaseCoordinates

private theorem duplicate (f : Nat → Nat → Bool)
    (anti : ∀i t,f i (t+2^i)= !f i t) (i t : Nat) :
    f i (t+2^(i+1))=f i t := by
  rw [Nat.pow_succ,show t+2^i*2=t+2^i+2^i by omega,anti,anti,Bool.not_not]

private theorem multiple (f : Nat → Nat → Bool)
    (anti : ∀i t,f i (t+2^i)= !f i t) (i t k : Nat) :
    f i (t+2^(i+1)*k)=f i t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,duplicate f anti,ih]

private theorem two_add (a b : Nat) : 2^(a+b)=2^a*2^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ,Nat.mul_assoc]

def unique (P : Nat → Prop) := ∃t,P t ∧ ∀u,P u → u=t

theorem below (f : Nat → Nat → Bool)
    (anti : ∀i t,f i (t+2^i)= !f i t) (i r t : Nat) (hi : i<r) :
    f i (t+2^r)=f i t := by
  have power : 2^r = 2^(i+1)*2^(r-(i+1)):=by
    rw [←two_add,show i+1+(r-(i+1))=r by omega]
  rw [power,multiple f anti]

/-- Every pattern occurs at exactly one time in every consecutive block of length 2^r.
The temporal origin need not be a multiple of the block length. -/
theorem unique_phase (f : Nat → Nat → Bool) (anti : ∀i t,f i (t+2^i)= !f i t)
    (origin : Nat) (pattern : Nat → Bool) (r : Nat) :
    unique (fun t=>t<2^r ∧ ∀i,i<r → f i (origin+t)=pattern i) := by
  induction r with
  | zero =>
    refine ⟨0,⟨by decide,fun i hi=>by omega⟩,?_⟩
    intro t ht
    have a:=ht.1
    simp only [Nat.pow_zero] at a
    omega
  | succ r ih =>
    obtain ⟨v,⟨hv,old⟩,only⟩:=ih
    let half:=2^r
    have big : 2^(r+1)=half+half := by change 2^(r+1)=2^r+2^r; rw [Nat.pow_succ]; omega
    have unchanged (i n : Nat) (hi : i<r) : f i (origin+(n+half))=f i (origin+n) := by
      rw [←Nat.add_assoc]
      exact below f anti i r (origin+n) hi
    have switched (n : Nat) : f r (origin+(n+half))= !f r (origin+n) := by
      rw [←Nat.add_assoc]
      exact anti r (origin+n)
    have choose_ok : ∃t,t<2^(r+1) ∧ ∀i,i<r+1 → f i (origin+t)=pattern i := by
      by_cases matchr : f r (origin+v)=pattern r
      · refine ⟨v,by rw [big]; dsimp [half]; omega,?_⟩
        intro i hi
        by_cases same:i=r
        · subst i; exact matchr
        · exact old i (by omega)
      · refine ⟨v+half,by rw [big]; dsimp [half]; omega,?_⟩
        intro i hi
        by_cases same:i=r
        · subst i
          rw [switched]
          cases a:f r (origin+v) <;> cases b:pattern r <;> simp_all
        · rw [unchanged i v (by omega)]
          exact old i (by omega)
    obtain ⟨t,ht⟩:=choose_ok
    refine ⟨t,ht,?_⟩
    have alternatives (n : Nat) (hn : n<2^(r+1) ∧ ∀i,i<r+1 → f i (origin+n)=pattern i) :
        n=v ∨ n=v+half := by
      by_cases lower:n<half
      · exact Or.inl (only n ⟨lower,fun i hi=>hn.2 i (by omega)⟩)
      · have small:n-half<half:=by rw [big] at hn; omega
        have add : n-half+half=n := by omega
        have hw (i : Nat) (hi : i<r) : f i (origin+(n-half))=pattern i := by
          rw [←unchanged i (n-half) hi,add]
          exact hn.2 i (by omega)
        have eq:=only (n-half) ⟨small,hw⟩
        exact Or.inr (by omega)
    intro n hn
    have blocked : ¬(f r (origin+v)=pattern r ∧ f r (origin+(v+half))=pattern r) := by
      rw [switched]
      intro h
      have impossible: (!pattern r)=pattern r := by simpa only [h.1] using h.2
      cases p:pattern r <;> simp_all
    have tn:=ht.2 r (by omega)
    have nn:=hn.2 r (by omega)
    rcases alternatives t ht with a|a <;> rcases alternatives n hn with b|b
    · omega
    · subst n; subst t; exact False.elim (blocked ⟨tn,nn⟩)
    · subst n; subst t; exact False.elim (blocked ⟨nn,tn⟩)
    · omega

end Rule30PhaseCoordinates
#print axioms Rule30PhaseCoordinates.below
#print axioms Rule30PhaseCoordinates.unique_phase
