import W51BlackWave
import W51ShortBlackRelease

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
  refine ⟨⟨fun t _ hi => on ⟨t,by omega⟩,by simpa only [Nat.zero_add] using off⟩,?_⟩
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
  · simpa only [Nat.zero_add] using (prefix_agreement f (model r) R agree r 0 (by dsimp only [R]; omega)).trans (show life (model r) r 0=false by simpa only [Nat.zero_add] using ray.1.2)
  · intro j positive inside
    exact (prefix_agreement f (model r) R agree r j (by dsimp only [R]; omega)).trans (ray.2 j positive)
  · exact (rightmost f R edge right r).1

/-- A finite prefix cylinder can be moved to the right through an
already-periodic eastern ray. The last coordinate condition keeps
every initial dependency on the common side of the cut. -/
private theorem from_right (f g : Int → Bool) (delta : Int) (agree : ∀ x, 1≤x → f (x+delta)=g x) :
    ∀ t : Nat, ∀ x : Int, (t : Int)+1≤x → life f t (x+delta)=life g t x := by
  intro t
  induction t with
  | zero => intro x room; exact agree x (by omega)
  | succ t ih =>
    intro x room
    change xor (life f t (x+delta-1)) (life f t (x+delta) || life f t (x+delta+1))=_
    rw [show x+delta-1=x-1+delta by omega,show x+delta+1=x+1+delta by omega,
      ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)] <;> rfl

private def cut (q : Nat) : Int := 12+6*(q : Int)

private def splice (r q e : Nat) (x : Int) : Bool :=
  if x≤cut q then model r x else if x≤cut q+16 then e.testBit (x-cut q-1).toNat else false

private def shortSeed (r e : Nat) (x : Int) : Bool :=
  if x≤0 then model r x else if x≤24 then e.testBit (x-1).toNat else false

private theorem shift_input (r q e : Nat) (x : Int) (positive : 1≤x) :
    splice r q e (x+6*(q : Int))=splice r 0 e x := by
  have start : cut 0=12 := by decide
  by_cases low : x≤12
  · rw [splice,if_pos (show x+6*(q : Int)≤cut q by unfold cut; omega),
      splice,if_pos (by omega)]
    simp only [model,if_neg (show ¬x+6*(q : Int) < -5 by omega),
      if_neg (show ¬x+6*(q : Int)<0 by omega),if_neg (show ¬x+6*(q : Int)=0 by omega),
      if_neg (show ¬x < -5 by omega),if_neg (show ¬x<0 by omega),if_neg (show ¬x=0 by omega)]
    congr 1
    omega
  · rw [splice,if_neg (show ¬x+6*(q : Int)≤cut q by unfold cut; omega),
      splice,if_neg (by omega)]
    by_cases room : x≤28
    · rw [if_pos (show x+6*(q : Int)≤cut q+16 by unfold cut; omega),if_pos (by omega),
        show x+6*(q : Int)-cut q-1=x-cut 0-1 by unfold cut; omega]
    · rw [if_neg (show ¬x+6*(q : Int)≤cut q+16 by unfold cut; omega),if_neg (by omega)]

private def smallWords : Nat → List Nat
  | 1 => [0,1,3,7,15,31,63,127,255,511,1023,2047,4095,8191,16383,32767,65535,131071]
  | 2 => [3,0,8,28,4,68,228,36,548,1828,292,4388,14628,2340,35108,117028,18724,280868]
  | 3 => [4,0,7,19,3,61,67,29,493,541,237,3949,4333,1901,31597,34669,15213,252781]
  | 4 => [3,0,28,0,56,136,232,8,152,920,1032,8088,3992,552,9768,58920,66088,517672]
  | 5 => [8,0,19,0,39,123,71,7,539,267,1019,2315,4587,491,7195,17131,39963,148203]
  | _ => []

private def tailWords : Nat → List Nat
  | 1 => [63,127,255,511,1023,2047]
  | 2 => [228,36,548,1828,292,4388]
  | 3 => [67,29,493,541,237,3949]
  | 4 => [232,8,152,920,1032,8088]
  | 5 => [71,7,539,267,1019,2315]
  | _ => []


private def Core (f : Int → Bool) (r d : Nat) : Prop :=
  (∀ t : Fin r, life f t.val 0=true) ∧ life f r 0=false ∧
  (∀ j : Fin (d-1), life f r ((j.val+1 : Nat) : Int)=false) ∧ life f r (d : Int)=true

private instance (f : Int → Bool) (r d : Nat) : Decidable (Core f r d) := by unfold Core; infer_instance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem small_cases : ∀ i : Fin 5, ∀ j : Fin 18, (i.val+1≤3 ∨ j.val+1≠4) →
    Core (shortSeed (i.val+1) ((smallWords (i.val+1)).getD j.val 0)) (i.val+1) (j.val+1) := by decide +kernel

private theorem tail_cases : ∀ i : Fin 5, ∀ j : Fin 6,
    Core (splice (i.val+1) 0 ((tailWords (i.val+1)).getD j.val 0)) (i.val+1) (19+j.val) := by decide +kernel

private theorem extend (r q e d : Nat) (small : r≤5) (positive : 0<r) (large : 19≤d)
    (base : Core (splice r 0 e) r d) : Core (splice r q e) r (d+6*q) := by
  have ray := model_clears r positive small
  have agrees (x : Int) (earlier : x≤cut q) : splice r q e x=model r x := if_pos earlier
  have front (j : Nat) (room : (j : Int)+r≤cut q) :
      life (splice r q e) r j=life (model r) r j :=
    prefix_agreement _ _ _ agrees r j room
  have tail (j : Nat) (inside : r+1≤j) :=
    from_right _ _ (6*(q : Int)) (shift_input r q e) r (j : Int) (by omega : (r : Int)+1≤j)
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    exact (prefix_agreement _ _ _ agrees t.val 0 (by unfold cut; omega)).trans
      (ray.1.1 t.val (Nat.zero_le _) (by have := t.isLt; omega))
  · exact (front 0 (by unfold cut; omega)).trans (by simpa only [Nat.zero_add] using ray.1.2)
  · intro i
    let j := i.val+1
    have max : j<d+6*q := by dsimp [j]; have := i.isLt; omega
    by_cases left : j≤6*q+r
    · exact (front j (by unfold cut; omega)).trans (ray.2 j (by dsimp [j]; omega))
    · let k := j-6*q
      have fits : r+1≤k := by dsimp only [k]; omega
      have eq := tail k fits
      rw [show (k : Int)+6*(q : Int)=(j : Int) by dsimp only [k]; omega] at eq
      have matchBase := base.2.2.1 ⟨k-1,by dsimp only [k]; omega⟩
      change life (splice r 0 e) r ((k-1+1 : Nat) : Int)=false at matchBase
      rw [show k-1+1=k by omega] at matchBase
      exact eq.trans matchBase
  · have eq := tail d (by omega)
    rw [show (d : Int)+6*(q : Int)=((d+6*q : Nat) : Int) by omega] at eq
    exact eq.trans base.2.2.2

/-- All positive first-black distances occur after one, two, or three
black ticks. After four or five ticks every positive distance except
four occurs. Each witness is a finite full configuration. -/
theorem all_distances (r d : Nat) (pos : 0<r) (short : r≤5) (nonzero : 0<d)
    (allowed : r≤3 ∨ d≠4) :
    ∃ (s : Nat → Int → Bool) (B : Int), Evolves s ∧
      (∀ x, x < -5 ∨ B<x → s 0 x=false) ∧
      W51.BlackWave.EndRun s 0 r 0 ∧ W51.ShortBlackRelease.FirstEast s r 0 (d-1) := by
  have packWitness (f : Int → Bool) (B : Int) (empty : ∀ x, x < -5 ∨ B<x → f x=false)
      (core : Core f r d) :
      ∃ (s : Nat → Int → Bool) (C : Int), Evolves s ∧
        (∀ x, x < -5 ∨ C<x → s 0 x=false) ∧
        W51.BlackWave.EndRun s 0 r 0 ∧ W51.ShortBlackRelease.FirstEast s r 0 (d-1) := by
    refine ⟨life f,B,fun _ _ => rfl,empty,⟨fun t _ hi => core.1 ⟨t,by omega⟩,by simpa only [Nat.zero_add] using core.2.1⟩,?_,?_⟩
    · intro i low
      simpa only [Int.zero_add] using core.2.2.1 ⟨i,low⟩
    · simpa only [Int.zero_add,show d-1+1=d by omega] using core.2.2.2
  let i : Fin 5 := ⟨r-1,by omega⟩
  have rei : i.val+1=r := by dsimp only [i]; omega
  by_cases early : d≤18
  · let j : Fin 18 := ⟨d-1,by omega⟩
    have rej : j.val+1=d := by dsimp only [j]; omega
    have core := small_cases i j
    rw [rei,rej] at core
    refine packWitness _ 24 ?_ (core allowed)
    intro x outside
    rcases outside with lo | hi
    · rw [shortSeed,if_pos (by omega),model,if_pos lo]
    · rw [shortSeed,if_neg (by omega),if_neg (by omega)]
  · let q := (d-19)/6
    let j : Fin 6 := ⟨(d-19)%6,Nat.mod_lt _ (by decide)⟩
    have rejoin : 19+j.val+6*q=d := by dsimp only [j,q]; omega
    have base := tail_cases i j
    rw [rei] at base
    let e := (tailWords r).getD j.val 0
    have ext := extend r q e (19+j.val) short pos (by omega) base
    rw [rejoin] at ext
    refine packWitness _ (cut q+16) ?_ ext
    intro x outside
    rcases outside with lo | hi
    · rw [splice,if_pos (by unfold cut; omega),model,if_pos lo]
    · rw [splice,if_neg (by omega),if_neg (by omega)]

def DistanceSet (r d : Nat) : Prop :=
  r≤3 ∨ (r≤5 ∧ d≠4) ∨
  ((r=6 ∨ r=7) ∧ (d=1 ∨ d=2 ∨ 5≤d ∧ d≤11)) ∨ (r=8 ∧ (d=1 ∨ d=2))

private theorem first_unique (s : Nat → Int → Bool) (T : Nat) (c : Int) (i j : Nat)
    (a : W51.ShortBlackRelease.FirstEast s T c i) (b : W51.ShortBlackRelease.FirstEast s T c j) : i=j := by
  by_cases lo : i<j
  · have on := a.2
    rw [b.1 i lo] at on
    contradiction
  · by_cases hi : j<i
    · have on := b.2
      rw [a.1 j hi] at on
      contradiction
    · omega

/-- The necessary distance bounds hold in any two-sided trajectory. -/
theorem physical_distance (s : Nat → Int → Bool) (ev : Evolves s) (r d : Nat) (positive : 0<r)
    (short : r≤8) (nonzero : 0<d) (run : W51.BlackWave.EndRun s 0 r 0)
    (actual : W51.ShortBlackRelease.FirstEast s r 0 (d-1)) : DistanceSet r d := by
  by_cases small : r≤3
  · exact Or.inl small
  · by_cases middle : r≤5
    · refine Or.inr (Or.inl ⟨middle,?_⟩)
      intro bad
      have forbids := W51.ShortBlackRelease.four s ev (r-4) 0
        (fun t lt => run.1 (r-4+t) (Nat.zero_le _) (by omega))
      rw [show r-4+4=r by omega] at forbids
      subst d
      exact forbids actual
    · by_cases under : r≤7
      · obtain ⟨j,mem,one⟩ := W51.ShortBlackRelease.six s ev (r-6) 0
          (fun t lt => run.1 (r-6+t) (Nat.zero_le _) (by omega))
        rw [show r-6+6=r by omega] at one
        have same := first_unique s r 0 j (d-1) one actual
        simp at mem
        unfold DistanceSet
        omega
      · have eq : r=8 := by omega
        subst r
        obtain ⟨j,mem,one⟩ := W51.ShortBlackRelease.eight s ev 0 0
          (fun t lt => by simpa only [Nat.zero_add] using run.1 t (Nat.zero_le _) (by omega))
        have same := first_unique s 8 0 j (d-1) one actual
        simp at mem
        unfold DistanceSet
        omega

/-- Complete first-eastern-black distance spectrum for all black
stretches shorter than the sponsor's rigid nine-tick reset. The
existential uses a finite two-sided initial configuration throughout. -/
theorem spectrum (r d : Nat) (positive : 0<r) (short : r≤8) (nonzero : 0<d) :
    (∃ (s : Nat → Int → Bool) (B : Int), Evolves s ∧
      (∀ x, x < -7 ∨ B<x → s 0 x=false) ∧
      W51.BlackWave.EndRun s 0 r 0 ∧ W51.ShortBlackRelease.FirstEast s r 0 (d-1)) ↔
        DistanceSet r d := by
  constructor
  · rintro ⟨s,B,ev,_,run,actual⟩
    exact physical_distance s ev r d positive short nonzero run actual
  · intro allowed
    by_cases early : r≤5
    · have yes : r≤3 ∨ d≠4 := by unfold DistanceSet at allowed; omega
      obtain ⟨s,B,ev,empty,run,first⟩ := all_distances r d positive early nonzero yes
      exact ⟨s,B,ev,fun x hx => empty x (by omega),run,first⟩
    · have yes : W51.ShortBlackRelease.Attainable r (d-1) := by
        unfold W51.ShortBlackRelease.Attainable
        unfold DistanceSet at allowed
        omega
      obtain ⟨s,ev,empty,black,white,first⟩ := W51.ShortBlackRelease.attained r (d-1) yes
      exact ⟨s,14,ev,empty,⟨fun t _ ht => black t (by omega),by simpa only [Nat.zero_add] using white⟩,first⟩

#print axioms physical_distance
#print axioms spectrum

#print axioms all_distances

#print axioms clear_ray
#print axioms unbounded
end W51.ShortBlackDistanceLimit
