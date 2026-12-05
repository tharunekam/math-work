import W51Word13Clock

namespace W51.Word13

abbrev Evolves (s : Nat → Int → Bool) : Prop :=
  ∀ t i, s (t+1) i=xor (s t (i-1)) (s t i || s t (i+1))

private def row (s : Nat → Int → Bool) (N t : Nat) : Nat :=
  encode (s (N+t) 1) (s (N+t) 2) (s (N+t) 3) (s (N+t) 4) (s (N+t) 5) (s (N+t) 6)

private theorem cancel (a b : Bool) : xor (xor a b) b=a := by cases a <;> cases b <;> rfl

/-- If an actual center claimed this word, its adjacent western column
would eventually repeat one of the two certified words. -/
theorem forced_west (s : Nat → Int → Bool) (update : Evolves s) (N : Nat)
    (center : ∀ t : Nat, s (N+t) 0=phaseBit (t%11)) :
    ∃ T c, c<2 ∧ ∀ n, s (N+(T+n)) (-1)=(pattern c).testBit ((T+n)%11) := by
  let outside := fun t : Nat => s (N+t) 7
  have bound (t : Nat) : row s N t<64 := encode_bound _ _ _ _ _ _
  have next (t : Nat) : row s N (t+1)=step (phaseBit (t%11)) (outside t) (row s N t) := by
    unfold row
    rw [show N+(t+1)=N+t+1 by omega,update (N+t) 1,update (N+t) 2,
      update (N+t) 3,update (N+t) 4,update (N+t) 5,update (N+t) 6,← center t]
    exact encode_step _ _ _ _ _ _ _ _
  have actual (t : Nat) : left (t%11) (row s N t)=s (N+t) (-1) := by
    have h := update (N+t) 0
    change s (N+t+1) 0=xor (s (N+t) (-1)) (s (N+t) 0 || s (N+t) 1) at h
    rw [show N+t+1=N+(t+1) by omega,center (t+1),center t] at h
    unfold left row
    rw [first_bit,show successor (t%11)=(t+1)%11 by unfold successor; omega,h]
    exact cancel _ _
  obtain ⟨T,c,small,forced⟩ := synchronized (row s N) outside bound next
  exact ⟨T,c,small,fun n => (actual (T+n)).symm.trans (forced n)⟩

private theorem exterior (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) : ∀ (t : Nat) (i : Int), i < -(t:Int) → s t i=false := by
  intro t
  induction t with
  | zero =>
    intro i hi
    rw [start]
    exact decide_eq_false (by omega)
  | succ t ih =>
    intro i hi
    rw [update,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]
    rfl

private theorem edge (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (t : Nat) : s t (-(t:Int))=true := by
  induction t with
  | zero => rw [start]; decide
  | succ t ih =>
    rw [update,exterior s start update t _ (by omega),exterior s start update t _ (by omega)]
    rw [show -((t+1:Nat):Int)+1= -(t:Int) by omega,ih]
    rfl

/-- Two adjacent persistent temporal periods would propagate arbitrarily
far west, contrary to the singleton's expanding left edge. -/
theorem no_west_pair (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (A p : Nat) (pos : 0<p)
    (west : ∀ t, A≤t → s (t+p) (-1)=s t (-1))
    (center : ∀ t, A≤t → s (t+p) 0=s t 0) : False := by
  let Rep (i : Int) := ∀ t : Nat, A≤t → s (t+p) i=s t i
  have push (i : Int) (here : Rep i) (right : Rep (i+1)) : Rep (i-1) := by
    intro t late
    have v := here (t+1) (by omega)
    rw [show t+1+p=t+p+1 by omega,update (t+p) i,update t i,here t late,right t late] at v
    exact (cancel _ _).symm.trans ((congrArg (fun a => xor a (s t i || s t (i+1))) v).trans (cancel _ _))
  have cone (d : Nat) : Rep (-(d:Int)-1) ∧ Rep (-(d:Int)) := by
    induction d with
    | zero => exact ⟨west,center⟩
    | succ d ih =>
      have lower := push (-(d:Int)-1) ih.1 (by simpa only [show -(d:Int)-1+1= -(d:Int) by omega] using ih.2)
      rw [show -((d+1:Nat):Int)= -(d:Int)-1 by omega]
      exact ⟨lower,ih.1⟩
  have h := (cone (A+p)).2 A (Nat.le_refl _)
  rw [edge s start update (A+p),exterior s start update A _ (by omega)] at h
  exact Bool.noConfusion h

/-- No onset or rotation of the period-eleven mask with black residues
0, 2 and 3 can be the eventual center column of the physical singleton. -/
theorem excluded (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (N : Nat) : ¬ (∀ t : Nat, s (N+t) 0=phaseBit (t%11)) := by
  intro h
  obtain ⟨T,c,_,w⟩ := forced_west s update N h
  let A := N+T
  apply no_west_pair s start update A 11 (by decide)
  · intro t late
    let n := t-A
    have l : N+(T+n)=t := by dsimp [n,A] at *; omega
    have u : N+(T+(n+11))=t+11 := by omega
    have first := w n
    have later := w (n+11)
    rw [l] at first
    rw [u,show (T+(n+11))%11=(T+n)%11 by omega] at later
    exact later.trans first.symm
  · intro t late
    have lo : N+(t-N)=t := by dsimp [A] at late; omega
    have hi : N+(t-N+11)=t+11 := by omega
    have first := h (t-N)
    have later := h (t-N+11)
    rw [lo] at first
    rw [hi,show (t-N+11)%11=(t-N)%11 by omega] at later
    exact later.trans first.symm

#print axioms forced_west
#print axioms no_west_pair
#print axioms excluded
end W51.Word13
