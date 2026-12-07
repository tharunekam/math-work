prelude
import Init.Omega

namespace Rule30WestPair

abbrev RowTrace := Nat → Nat → Bool

def Back (w : RowTrace) : Prop :=
  ∀ t j, w t (j+2) = (w (t+1) (j+1) ^^ (w t (j+1) || w t j))

def rise (b c : Bool) := c && !b

def WhitePair (w : RowTrace) (k t : Nat) : Prop :=
  w t (k+2)=w (k+t) 0 ∧ w t (k+3)=rise (w (k+t) 0) (w (k+t+1) 0)

private theorem rise_xor : ∀ b c : Bool, (b=true → c=true) →
    (c ^^ b)=rise b c := by decide

private theorem next_odd : ∀ b c d : Bool, (b=true → c=true) → (c=true → d=true) →
    (rise c d ^^ (rise b c || b))=d := by decide

private theorem next_even : ∀ b c d e : Bool, (c=true → d=true) → (d=true → e=true) →
    (e ^^ (d || rise b c))=rise d e := by decide

private theorem extend_odd {w : RowTrace} {N k t : Nat} (back : Back w)
    (mon : ∀ s, s<N → w s 0=true → w (s+1) 0=true)
    (near : WhitePair w k t) (later : WhitePair w k (t+1)) (lim : k+t+2≤N) :
    w t (k+4)=w (k+t+2) 0 := by
  have e:=back t (k+2)
  change w t (k+4) = (w (t+1) (k+3) ^^ (w t (k+3) || w t (k+2))) at e
  rw [later.2,near.2,near.1] at e
  exact e.trans (next_odd _ _ _ (mon (k+t) (by omega)) (mon (k+t+1) (by omega)))

/-- During a white center run the immediate eastern temporal word is monotone.
Its shifted level and its successive rise reconstruct every western pair. -/
theorem white_pairs {w : RowTrace} {N : Nat} (back : Back w)
    (zero : ∀ t, t≤N → w t 1=false)
    (mon : ∀ t, t<N → w t 0=true → w (t+1) 0=true)
    (j t : Nat) (lim : 2*j+t+2≤N) : WhitePair w (2*j) t := by
  induction j generalizing t with
  | zero =>
    have first (i : Nat) (hi : i+1≤N) : w i 2=w i 0 := by
      have e:=back i 0
      rw [zero (i+1) hi,zero i (by omega)] at e
      simpa using e
    constructor
    · simpa using first t (by omega)
    · have e:=back t 1
      rw [first (t+1) (by omega),first t (by omega),zero t (by omega)] at e
      simpa using e.trans (by simpa using rise_xor (w t 0) (w (t+1) 0) (mon t (by omega)))
  | succ j ih =>
    let k:=2*j
    have K : k=2*j := rfl
    have eqk : 2*(j+1)=k+2 := by dsimp [k]; omega
    rw [eqk] at lim ⊢
    have near : WhitePair w k t := ih t (by omega)
    have middle : WhitePair w k (t+1) := ih (t+1) (by omega)
    have late : WhitePair w k (t+2) := ih (t+2) (by omega)
    have u:=extend_odd back mon near middle (by omega)
    have v:=extend_odd back mon middle late (by omega)
    constructor
    · change w t (k+4)=w ((k+2)+t) 0
      rwa [show k+2+t=k+t+2 by omega]
    · have e:=back t (k+3)
      change w t (k+5) = (w (t+1) (k+4) ^^ (w t (k+4) || w t (k+3))) at e
      rw [v,u,near.2] at e
      have res:=e.trans (next_even _ _ _ _ (mon (k+t+1) (by omega)) (mon (k+t+2) (by omega)))
      change w t (k+5)=rise (w (k+2+t) 0) (w (k+2+t+1) 0)
      rwa [show k+2+t=k+t+2 by omega]

/-- A black center run forces a stationary checkerboard in its western cone. -/
theorem black_pairs {w : RowTrace} {N : Nat} (back : Back w)
    (one : ∀ t, t≤N → w t 1=true) (j t : Nat) (lim : 2*j+t+2≤N) :
    w t (2*j+2)=false ∧ w t (2*j+3)=true := by
  induction j generalizing t with
  | zero =>
    have first (i : Nat) (hi : i+1≤N) : w i 2=false := by
      have e:=back i 0
      rw [one (i+1) hi,one i (by omega)] at e
      simpa using e
    constructor
    · exact first t (by omega)
    · have e:=back t 1
      rw [first (t+1) (by omega),first t (by omega),one t (by omega)] at e
      exact e
  | succ j ih =>
    let k:=2*j
    have K : k=2*j := rfl
    have eqk : 2*(j+1)=k+2 := by dsimp [k]; omega
    rw [eqk] at lim ⊢
    have odd (i : Nat) (hi : k+i+3≤N) : w i (k+4)=false := by
      have p : w i (k+2)=false ∧ w i (k+3)=true := ih i (by omega)
      have q : w (i+1) (k+2)=false ∧ w (i+1) (k+3)=true := ih (i+1) (by omega)
      have e:=back i (k+2)
      change w i (k+4) = (w (i+1) (k+3) ^^ (w i (k+3) || w i (k+2))) at e
      rw [q.2,p.2,p.1] at e
      exact e
    refine ⟨odd t (by omega),?_⟩
    have p : w t (k+2)=false ∧ w t (k+3)=true := ih t (by omega)
    have e:=back t (k+3)
    change w t (k+5) = (w (t+1) (k+4) ^^ (w t (k+4) || w t (k+3))) at e
    rw [odd (t+1) (by omega),odd t (by omega),p.2] at e
    exact e

end Rule30WestPair
#print axioms Rule30WestPair.white_pairs
#print axioms Rule30WestPair.black_pairs
