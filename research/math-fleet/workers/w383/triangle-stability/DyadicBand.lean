import StabilityRank

namespace Rule30TriangleBand
open Rule30TriangleStability (bad pack6)

def ether (n : Nat) := decide (n%5<3)

def phaseOf (a b c d e f : Bool) : Nat :=
  let w:=pack6 a b c d e f
  if w=39 then 0 else if w=51 then 1 else if w=57 then 2
  else if w=28 then 3 else if w=14 then 4 else 5

private def select7 (a b c d e f g : Bool) : Nat → Bool
  | 0=>a | 1=>b | 2=>c | 3=>d | 4=>e | 5=>f | _=>g

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private theorem finite_fit : ∀ a b c d e f g : Bool, bad a b c d e f g=0 →
    let q:=phaseOf a b c d e f
    q<5 ∧ phaseOf b c d e f g=(q+1)%5 ∧
      ∀i : Fin 7, select7 a b c d e f g i.val=ether (q+i.val) := by decide

def atPhase (f : Nat → Bool) (j : Nat) :=
  phaseOf (f j) (f (j+1)) (f (j+2)) (f (j+3)) (f (j+4)) (f (j+5))

def defect (f : Nat → Bool) (j : Nat) :=
  bad (f j) (f (j+1)) (f (j+2)) (f (j+3)) (f (j+4)) (f (j+5)) (f (j+6))

private theorem fit (f : Nat → Bool) (j : Nat) (h : defect f j=0) :
    atPhase f j<5 ∧ atPhase f (j+1)=(atPhase f j+1)%5 ∧
      ∀i, i≤6 → f (j+i)=ether (atPhase f j+i) := by
  have e:=finite_fit _ _ _ _ _ _ _ h
  refine ⟨e.1,e.2.1,?_⟩
  intro i hi
  have p:=e.2.2 ⟨i,by omega⟩
  have hsplit : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases hsplit with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact p

theorem band_phase (f : Nat → Bool) (R L : Nat) (h : ∀i, i≤L → defect f (R+i)=0) :
    ∃p : Nat, p<5 ∧ ∀i, i≤L+6 → f (R+i)=ether (p+i) := by
  have start:=fit f R (by simpa using h 0 (Nat.zero_le _))
  let p:=atPhase f R
  have phase (i : Nat) (hi : i≤L) : atPhase f (R+i)=(p+i)%5 := by
    induction i with
    | zero => simpa [p] using (Nat.mod_eq_of_lt start.1).symm
    | succ i ih =>
      have next:=(fit f (R+i) (h i (by omega))).2.1
      rw [ih (by omega)] at next
      change atPhase f (R+i+1)=_ 
      rw [next]
      omega
  refine ⟨p,start.1,?_⟩
  intro i hi
  let a:=min i L
  let b:=i-a
  have ha : a≤L := Nat.min_le_right _ _
  have hb : b≤6 := by dsimp [a,b]; omega
  have e:=(fit f (R+a) (h a ha)).2.2 b hb
  rw [phase a ha] at e
  have ab : a+b=i := by dsimp [a,b]; omega
  have index : R+a+b=R+i := by omega
  have canon : ether ((p+a)%5+b)=ether (p+i) := by
    unfold ether
    have same : ((p+a)%5+b)%5=(p+i)%5 := by omega
    rw [same]
  rwa [index,canon] at e

private theorem reduce (n i : Nat) : ether (n%5+i)=ether (n+i) := by
  unfold ether
  rw [show (n%5+i)%5=(n+i)%5 by omega]

private theorem phase_unique (p q : Nat) (h : ∀i : Fin 5, ether (p+i.val)=ether (q+i.val)) :
    p%5=q%5 := by
  have finite : ∀ a b : Fin 5, (∀ i : Fin 5, ether (a.val+i.val)=ether (b.val+i.val)) → a.val=b.val := by decide
  apply finite ⟨p%5,Nat.mod_lt _ (by decide)⟩ ⟨q%5,Nat.mod_lt _ (by decide)⟩
  intro i
  simpa only [reduce] using h i

private theorem ether_step (n : Nat) : ether (n+3)=FourStrip.rule (ether n) (ether (n+1)) (ether (n+2)) := by
  have finiteStep : ∀i : Fin 5, ether (i.val+3)=FourStrip.rule (ether (i.val+0)) (ether (i.val+1)) (ether (i.val+2)) := by decide
  have h:=finiteStep ⟨n%5,Nat.mod_lt _ (by decide)⟩
  have hn : ether (n%5)=ether n := by simp [ether]
  simpa only [reduce,Nat.add_zero,hn] using h

theorem moving_patch (u : Nat → Nat → Bool)
    (law : ∀ t j, u (t+1) (j+2)=FourStrip.rule (u t j) (u t (j+1)) (u t (j+2)))
    (a R L p : Nat) (starts : ∀ i, i≤L → u a (R+i)=ether (p+i)) :
    ∀ d i, i+2*d≤L → u (a+d) (R+i+2*d)=ether (p+i+3*d) := by
  intro d
  induction d with
  | zero => intro i hi; simpa using starts i (by simpa using hi)
  | succ d ih =>
    intro i hi
    have h0:=ih i (by omega)
    have h1:=ih (i+1) (by omega)
    have h2:=ih (i+2) (by omega)
    rw [show a+(d+1)=a+d+1 by omega,show R+i+2*(d+1)=R+i+2*d+2 by omega,law,h0,
      show R+i+2*d+1=R+(i+1)+2*d by omega,h1,show R+i+2*d+2=R+(i+2)+2*d by omega,h2]
    rw [show p+(i+1)+3*d=p+i+3*d+1 by omega,show p+(i+2)+3*d=p+i+3*d+2 by omega,
      show p+i+3*(d+1)=p+i+3*d+3 by omega]
    exact (ether_step _).symm

/-- Two rows at the repeat time of the left seven cells cannot both be
free of defects throughout this fixed finite band. -/
theorem defect_band (u : Nat → Nat → Bool)
    (law : ∀ t j, u (t+1) (j+2)=FourStrip.rule (u t j) (u t (j+1)) (u t (j+2)))
    (a R h : Nat) (nonfive : h%5≠0)
    (repeatLeft : ∀i : Fin 7, u (a+h) (R+i.val)=u a (R+i.val)) :
    ∃ i, i≤2*h ∧ (defect (u a) (R+i)≠0 ∨ defect (u (a+h)) (R+i)≠0) := by
  classical
  apply Classical.byContradiction
  intro badBand
  have clean (i : Nat) (le : i≤2*h) : defect (u a) (R+i)=0 ∧ defect (u (a+h)) (R+i)=0 := by
    constructor
    · apply Classical.byContradiction
      intro no; exact badBand ⟨i,le,Or.inl no⟩
    · apply Classical.byContradiction
      intro no; exact badBand ⟨i,le,Or.inr no⟩
  obtain ⟨p,hp,first⟩:=band_phase (u a) R (2*h) (fun i hi=>(clean i hi).1)
  obtain ⟨q,hq,second⟩:=band_phase (u (a+h)) R (2*h) (fun i hi=>(clean i hi).2)
  have same:=phase_unique p q (by
    intro i
    have e:=repeatLeft ⟨i.val,by omega⟩
    rw [first i.val (by omega),second i.val (by omega)] at e
    exact e.symm)
  rw [Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq] at same
  subst q
  have clock:=phase_unique (p+3*h) (p+2*h) (by
    intro i
    have e:=moving_patch u law a R (2*h+6) p first h i.val (by omega)
    have v:=second (i.val+2*h) (by omega)
    rw [show R+i.val+2*h=R+(i.val+2*h) by omega,v] at e
    rw [show p+(i.val+2*h)=p+2*h+i.val by omega,show p+i.val+3*h=p+3*h+i.val by omega] at e
    exact e.symm)
  omega

theorem dyadic_nonfive (k : Nat) : (2^k)%5≠0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    have bound : 2^k%5<5 := Nat.mod_lt _ (by decide)
    omega

end Rule30TriangleBand
#print axioms Rule30TriangleBand.band_phase
#print axioms Rule30TriangleBand.moving_patch
#print axioms Rule30TriangleBand.defect_band
#print axioms Rule30TriangleBand.dyadic_nonfive
