prelude
import InteriorCenter

namespace Rule30FirstDifference

open Rule30DyadicAnd (Orbit Seed Law)

def cell (x : Orbit) (j t : Nat) := x t ((t:Int)-(j:Int))

private theorem edge (x : Orbit) (seed : Seed x) (law : Law x) (t : Nat) :
    cell x 0 t=true := by
  simpa [cell] using (Rule30InteriorCenter.endpoints x seed law t).2

private theorem second (x : Orbit) (seed : Seed x) (law : Law x) (t : Nat) :
    cell x 1 (t+1)= !cell x 1 t := by
  change x (t+1) (((t+1:Nat):Int)-1)= !x t ((t:Int)-1)
  rw [show ((t+1:Nat):Int)-1=(t:Int) by omega,law,(Rule30InteriorCenter.endpoints x seed law t).2]
  simp

theorem step (x : Orbit) (law : Law x) (j t : Nat) :
    cell x (j+2) (t+1)=(cell x (j+2) t ^^ (cell x (j+1) t || cell x j t)) := by
  unfold cell
  rw [law]
  rw [show ((t+1:Nat):Int)-((j+2:Nat):Int)-1=(t:Int)-((j+2:Nat):Int) by omega,
    show ((t+1:Nat):Int)-((j+2:Nat):Int)=(t:Int)-((j+1:Nat):Int) by omega,
    show (t:Int)-((j+1:Nat):Int)+1=(t:Int)-(j:Int) by omega]

private theorem gate (a b c : Bool) : ((a ^^ c)=(b ^^ c)) ↔ a=b := by
  cases a <;> cases b <;> cases c <;> decide

private theorem stable (x : Orbit) (seed : Seed x) (law : Law x) (k t u : Nat)
    (lowerEq : ∀ i,i<k → cell x i t=cell x i u) :
    (cell x k (t+1)=cell x k (u+1)) ↔ cell x k t=cell x k u := by
  cases k with
  | zero => simp only [edge x seed law]
  | succ k =>
    cases k with
    | zero => rw [second x seed law,second x seed law]; simp
    | succ j =>
      rw [step x law,step x law,lowerEq (j+1) (by omega),lowerEq j (by omega),gate]

private theorem minimal (P : Nat → Prop) (n : Nat) (h : ∃k,k≤n ∧ P k) :
    ∃j,j≤n ∧ P j ∧ ∀ i,i<j → ¬P i := by
  classical
  induction n with
  | zero =>
    obtain ⟨k,hk,hp⟩:=h
    have e : k=0:=by omega
    exact ⟨0,by decide,e ▸ hp,by intro i hi; omega⟩
  | succ n ih =>
    by_cases earlier : ∃ k,k≤n ∧ P k
    · obtain ⟨j,hj,hp,lo⟩:=ih earlier
      exact ⟨j,by omega,hp,lo⟩
    · obtain ⟨k,hk,hp⟩:=h
      have e:k=n+1:=by apply Classical.byContradiction; intro bad; exact earlier ⟨k,by omega,hp⟩
      exact ⟨n+1,by omega,e ▸ hp,fun i hi hh=>earlier ⟨i,by omega,hh⟩⟩

/-- The least spatial discrepancy between two right-coordinate rows persists at every later tick. -/
theorem persistence (x : Orbit) (seed : Seed x) (law : Law x) (j p : Nat)
    (low : ∀i,i<j → cell x i p=cell x i 0) :
    ∀t k,k≤j → ((cell x k (p+t)=cell x k t) ↔ (cell x k p=cell x k 0)) := by
  intro t
  induction t with
  | zero => intro k hk; simp
  | succ t ih =>
    intro k hk
    have z:=stable x seed law k (p+t) t (fun i hi=>(ih i (by omega)).2 (low i (by omega)))
    simpa only [Nat.add_succ] using z.trans (ih k hk)

/-- For every positive lag, one fixed genuine moving coordinate flips at that lag at every age.
Every earlier coordinate is periodic at that lag. A witness always lies at most 2p from the edge. -/
theorem all_lags (x : Orbit) (seed : Seed x) (law : Law x) (p : Nat) (hp : 0<p) :
    ∃j,0<j ∧ j≤2*p ∧
      (∀t,cell x j (t+p)= !cell x j t) ∧
      ∀i,i<j → ∀t,cell x i (t+p)=cell x i t := by
  have yes : cell x (2*p) p=true := by
    simpa only [cell,show (p:Int)-((2*p:Nat):Int)= -(p:Int) by omega]
      using (Rule30InteriorCenter.endpoints x seed law p).1
  have no : cell x (2*p) 0=false := by
    unfold cell
    rw [seed,decide_eq_false (by omega)]
  let P (i : Nat):=cell x i p≠cell x i 0
  obtain ⟨j,hj,diff,lo⟩:=minimal P (2*p) ⟨2*p,Nat.le_refl _,by dsimp [P]; rw [yes,no]; decide⟩
  have low (i : Nat) (hi : i<j) : cell x i p=cell x i 0 := by
    apply Classical.byContradiction; intro ne
    exact lo i hi ne
  have pers:=persistence x seed law j p low
  have pos : 0<j := by
    apply Classical.byContradiction; intro bad
    have e:j=0:=by omega
    exact diff (by rw [e,edge x seed law,edge x seed law])
  refine ⟨j,pos,hj,?_,?_⟩
  · intro t
    have neq : cell x j (t+p)≠cell x j t := fun eq=>diff ((pers t j (by omega)).1
      ((congrArg (cell x j) (Nat.add_comm p t)).trans eq))
    cases a:cell x j (t+p) <;> cases b:cell x j t <;> simp_all
  · intro i hi t
    simpa only [Nat.add_comm t p] using (pers t i (by omega)).2 (low i hi)

end Rule30FirstDifference
#print axioms Rule30FirstDifference.persistence
#print axioms Rule30FirstDifference.all_lags
