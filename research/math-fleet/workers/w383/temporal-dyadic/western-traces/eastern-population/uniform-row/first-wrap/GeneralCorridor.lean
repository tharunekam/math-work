prelude
import EightColumnCorridor

namespace Rule30GeneralCorridor
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (west front)
open Rule30PairedRecords (Agrees)
open Rule30EightColumnCorridor (recover reconstruct)

/-- Western reconstruction at distance j uses at most floor(j/2) future observations. -/
theorem local_recover (u v u' v' : Nat→Bool) : ∀(j t : Nat),
    (∀s,t≤s→s≤t+j/2→u s=u' s) →
    (∀s,t≤s→s≤t+j/2→v s=v' s) →
    recover u v j t=recover u' v' j t
  | 0,t,a,_=>a t (Nat.le_refl _) (by omega)
  | 1,t,_,b=>b t (Nat.le_refl _) (by omega)
  | j+2,t,a,b=>by
    rw [recover,recover]
    rw [local_recover u v u' v' j (t+1) (fun s lo hi=>a s (by omega) (by omega))
      (fun s lo hi=>b s (by omega) (by omega)),
      local_recover u v u' v' (j+1) t (fun s lo hi=>a s lo (by omega)) (fun s lo hi=>b s lo (by omega)),
      local_recover u v u' v' j t (fun s lo hi=>a s lo (by omega)) (fun s lo hi=>b s lo (by omega))]

/-- Every pair of actual ring/line first-wrap coincidences imposes a finite relation on
the temporal trace immediately to the west of its eastern white boundary. -/
theorem relation (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m d t : Nat) (pos : 0<m) (early : t<2*m) (l : Agrees x m) (r : Agrees x (m+d)) :
    recover (fun _=>false) (fun i=>west x (((2*(m+d):Nat):Int)-2) (t+i)) (2*d) 0=false := by
  let D:Int:=((2*(m+d):Nat):Int)-1
  let u:=fun i:Nat=>west x D (t+i)
  let v:=fun i:Nat=>west x (D-1) (t+i)
  have east:=(Rule30FirstWrap.first_wrap x ux seed (2*(m+d)) (by omega)).mp r
  have left:=(Rule30FirstWrap.first_wrap x ux seed (2*m) (by omega)).mp l
  have first : ∀s,0≤s→s≤0+(2*d)/2→u s=false := by
    intro s _ hs
    simpa only [u, D, west] using east (t+s) (by omega)
  have h:=local_recover u v (fun _=>false) v (2*d) 0 first (fun _ _ _=>rfl)
  have eq:=reconstruct x ux D t (2*d) 0
  have z : recover (fun _=>false) v (2*d) 0=false := by
    rw [←h,eq,Nat.add_zero]
    simpa only [west,show D-((2*d:Nat):Int)=((2*m:Nat):Int)-1 by dsimp [D];omega] using left t early
  simpa only [v,show D-1=((2*(m+d):Nat):Int)-2 by dsimp [D];omega] using z

/-- Read the same universal constraint on the actual even-index front samples. -/
theorem sampled (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m d i : Nat) (pos : 0<m) (lag : 0<d) (age : d+i≤m) (l : Agrees x m) (r : Agrees x (m+d)) :
    recover (fun _=>false) (fun j=>front x ((2*(i+j):Nat):Int) (m+d-1+i+j)) (2*d) 0=false := by
  have h:=relation x ux seed m d (m+d-1+i) pos (by omega) l r
  have he (j : Nat) : west x (((2*(m+d):Nat):Int)-2) (m+d-1+i+j)=
      front x ((2*(i+j):Nat):Int) (m+d-1+i+j) := by
    unfold west front
    congr 1;omega
  simpa only [he] using h

end Rule30GeneralCorridor
#print axioms Rule30GeneralCorridor.local_recover
#print axioms Rule30GeneralCorridor.relation
#print axioms Rule30GeneralCorridor.sampled
