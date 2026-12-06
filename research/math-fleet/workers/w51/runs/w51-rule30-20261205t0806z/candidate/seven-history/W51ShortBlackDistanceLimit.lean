import W51BlackWave

/-! Five or fewer black ticks never give a uniform upper bound on the
distance to the first eastern black. The finite witnesses truncate
one of five period-six eastern rays. In combination with
W51.ShortBlackRelease.six, six is the least possible cutoff. -/
namespace W51.ShortBlackDistanceLimit

open W51.SevenHistory

private def westCode : Nat → Nat
  | 1 => 1
  | 2 => 0
  | 3 => 6
  | 4 => 2
  | _ => 26

private def eastCode : Nat → Nat
  | 1 => 63
  | 2 => 36
  | 3 => 45
  | 4 => 40
  | _ => 43

private def model (r : Nat) (x : Int) : Bool :=
  if x < -5 then false else if x<0 then (westCode r).testBit ((-x-1).toNat)
  else if x=0 then true else (eastCode r).testBit ((x.toNat-1)%6)

private def life (f : Int → Bool) : Nat → Int → Bool
  | 0,x => f x
  | t+1,x => xor (life f t (x-1)) (life f t x || life f t (x+1))

private theorem prefix_agreement (f g : Int → Bool) (B : Int) (eq : ∀ x, x≤B → f x=g x) :
    ∀ t x, x+(t : Nat)≤B → life f t x=life g t x := by
  intro t
  induction t with
  | zero => intro x small; exact eq x (by omega)
  | succ t ih =>
    intro x small
    change xor (life f t (x-1)) (life f t x || life f t (x+1))=_
    rw [ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)] <;> rfl

private theorem shift (r t : Nat) (x : Int) (inside : (t : Int)+1≤x) :
    life (model r) t (x+6)=life (model r) t x := by
  induction t generalizing x with
  | zero =>
    change model r (x+6)=model r x
    simp only [model,if_neg (show ¬x+6 < -5 by omega),if_neg (show ¬x+6<0 by omega),
      if_neg (show ¬x+6=0 by omega),if_neg (show ¬x < -5 by omega),
      if_neg (show ¬x<0 by omega),if_neg (show ¬x=0 by omega)]
    have same : ((x+6).toNat-1)%6=(x.toNat-1)%6 := by omega
    rw [same]
  | succ t ih =>
    change xor (life (model r) t (x+6-1)) (life (model r) t (x+6) || life (model r) t (x+6+1))=_
    rw [show x+6-1=(x-1)+6 by omega,show x+6+1=(x+1)+6 by omega,
      ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)] <;> rfl

private def Facts (r : Nat) : Prop :=
  (∀ t : Fin r, life (model r) t.val 0=true) ∧ life (model r) r 0=false ∧
  (∀ j : Fin (r+6), life (model r) r ((j.val+1 : Nat) : Int)=false) ∧ (eastCode r).testBit 5=true

private instance (r : Nat) : Decidable (Facts r) := by unfold Facts; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table : ∀ i : Fin 5, Facts (i.val+1) := by decide +kernel

private theorem facts (r : Nat) (pos : 0<r) (small : r≤5) : Facts r := by
  have cert := table ⟨r-1,by omega⟩
  change Facts (r-1+1) at cert
  rwa [show r-1+1=r by omega] at cert

private theorem rightmost (f : Int → Bool) (R : Int) (on : f R=true) (empty : ∀ x, R<x → f x=false) :
    ∀ t : Nat, life f t (R+(t : Int))=true ∧ ∀ x, R+(t : Int)<x → life f t x=false := by
  intro t
  induction t with
  | zero => simpa only [Int.natCast_zero,Int.add_zero,life] using And.intro on empty
  | succ t ih =>
    constructor
    · let x := R+((t+1 : Nat) : Int)
      change xor (life f t (x-1)) (life f t x || life f t (x+1))=true
      rw [show x-1=R+(t : Int) by dsimp only [x]; omega,ih.1,
        ih.2 x (by dsimp only [x]; omega),ih.2 (x+1) (by dsimp only [x]; omega)] <;> rfl
    · intro x above
      change xor (life f t (x-1)) (life f t x || life f t (x+1))=false
      rw [ih.2 (x-1) (by omega),ih.2 x (by omega),ih.2 (x+1) (by omega)] <;> rfl

/-- A single explicit infinite row for each short duration turns its
entire eastern half white. The center's black stretch ends at that time. -/
private theorem model_clears (r : Nat) (pos : 0<r) (small : r≤5) :
    W51.BlackWave.EndRun (life (model r)) 0 r 0 ∧
      ∀ j : Nat, 0<j → life (model r) r (j : Int)=false := by
  obtain ⟨on,off,first,_⟩ := facts r pos small
  refine ⟨⟨fun t _ hi => on ⟨t,by omega⟩,off⟩,?_⟩
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro positive
    by_cases low : j≤r+6
    · have atJ := first ⟨j-1,by omega⟩
      change life (model r) r ((j-1+1 : Nat) : Int)=false at atJ
      rwa [show j-1+1=j by omega] at atJ
    · have same := shift r r ((j-6 : Nat) : Int) (by omega)
      rw [show ((j-6 : Nat) : Int)+6=(j : Int) by omega] at same
      exact same.trans (ih (j-6) (by omega) (by omega))

theorem clear_ray (r : Nat) (pos : 0<r) (small : r≤5) :
    ∃ s : Nat → Int → Bool, Evolves s ∧ W51.BlackWave.EndRun s 0 r 0 ∧
      ∀ j : Nat, 0<j → s r (j : Int)=false :=
  ⟨life (model r),fun _ _ => rfl,model_clears r pos small⟩

/-- For every proposed distance bound N, there is a finite two-sided
initial row with a first eastern black strictly beyond N when its
r-tick black stretch ends. This holds for every r from one to five. -/
theorem unbounded (r N : Nat) (pos : 0<r) (small : r≤5) :
    ∃ (s : Nat → Int → Bool) (R : Nat), Evolves s ∧
      (∀ x, x < -5 ∨ (R : Int)<x → s 0 x=false) ∧
      W51.BlackWave.EndRun s 0 r 0 ∧
      (∀ j : Nat, 0<j → j≤N → s r (j : Int)=false) ∧
      N<R+r ∧ s r ((R+r : Nat) : Int)=true := by
  let R := 6*(N+r+2)
  let f (x : Int) := if x≤(R : Int) then model r x else false
  have agree (x : Int) (early : x≤(R : Int)) : f x=model r x := if_pos early
  have edge : f (R : Int)=true := by
    rw [agree _ (Int.le_refl _)]
    simp only [model,if_neg (show ¬(R : Int) < -5 by dsimp only [R]; omega),
      if_neg (show ¬(R : Int)<0 by dsimp only [R]; omega),
      if_neg (show ¬(R : Int)=0 by dsimp only [R]; omega)]
    have idx : ((R : Int).toNat-1)%6=5 := by dsimp only [R]; omega
    rw [idx]
    exact (facts r pos small).2.2.2
  have right (x : Int) (far : (R : Int)<x) : f x=false := if_neg (by omega)
  have ray := model_clears r pos small
  refine ⟨life f,R,fun _ _ => rfl,?_,⟨?_,?_⟩,?_,by dsimp only [R]; omega,?_⟩
  · intro x outside
    rcases outside with lo | hi
    · have fits : x≤(R : Int) := by omega
      change f x=false
      rw [agree x fits,model,if_pos lo]
    · exact right x hi
  · intro t lo hi
    exact (prefix_agreement f (model r) R agree t 0 (by dsimp only [R]; omega)).trans (ray.1.1 t lo hi)
  · exact (prefix_agreement f (model r) R agree r 0 (by dsimp only [R]; omega)).trans ray.1.2
  · intro j positive inside
    exact (prefix_agreement f (model r) R agree r j (by dsimp only [R]; omega)).trans (ray.2 j positive)
  · exact (rightmost f R edge right r).1

#print axioms clear_ray
#print axioms unbounded
end W51.ShortBlackDistanceLimit
