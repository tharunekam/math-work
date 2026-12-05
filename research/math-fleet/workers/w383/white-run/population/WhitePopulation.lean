import WhiteHealing

namespace Rule30WhitePopulation
open Rule30WhiteProfile Rule30WhiteGap

/-- Number of true entries at indices strictly below m. -/
def tally (f : Nat→Bool) : Nat→Nat
  | 0 => 0
  | m+1 => tally f m + (if f m then 1 else 0)

theorem tally_extend (f : Nat→Bool) (j m : Nat) (jm : j≤m) :
    tally f m+j≤tally f j+m := by
  induction m with
  | zero => have h : j=0 := by omega; subst j; omega
  | succ m ih =>
    by_cases e : j=m+1
    · subst j; omega
    · have h:=ih (by omega)
      rw [tally]
      split <;> omega

theorem tally_zero (f : Nat→Bool) (m : Nat) (h : ∀j<m, f j=false) : tally f m=0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tally,ih (fun j hj=>h j (by omega)),h m (by omega)]
    rfl

/-- The exact finite count of black cells in the light cone. Half-lines are
indexed separately so that the origin appears exactly once. -/
def population (x : Nat→Int→Bool) (a : Nat) : Nat :=
  tally (fun m=>x a (-(m:Int))) (a+1) + tally (fun j : Nat=>x a ((j+1:Nat):Int)) a

theorem early_left (f : Nat→Bool) (d n : Nat)
    (known : ∀m<n, f m=pattern d (m+1)) (dn : d<n) :
    2*tally f n+d≤n+2 := by
  have zero : tally f d=0 := by
    apply tally_zero
    intro j hj
    rw [known j (by omega)]
    simp [pattern,show j≠d by omega,show ¬d<j by omega]
  have pair (j : Nat) (dj : d<j) (jn : j+1<n) :
      tally f (j+2)=tally f j+1 := by
    rw [tally,tally,known j (by omega),known (j+1) jn]
    by_cases h : j%2=1
    · simp [pattern,show j≠d by omega,show j+1≠d by omega,dj,
        show d<j+1 by omega,h,show (j+1)%2≠1 by omega]
    · simp [pattern,show j≠d by omega,show j+1≠d by omega,dj,
        show d<j+1 by omega,h,show (j+1)%2=1 by omega]
  have bound (m : Nat) : m≤n → d<m → 2*tally f m+d≤m+2 := by
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro mn dm
      by_cases low : m≤d+2
      · have e:=tally_extend f d m (by omega)
        omega
      · have e:=ih (m-2) (by omega) (by omega) (by omega)
        have q:=pair (m-2) (by omega) (by omega)
        rw [show m-2+2=m by omega] at q
        omega
  exact bound n (by omega) dn

theorem white_run_population (x : Nat→Int→Bool) (law : correct x) (seed : single x)
    (a n : Nat) (run : ∀k<n,x (a+k) 0=false) :
    17*n+4*population x a≤17*a+48 := by
  let left := fun m : Nat=>x a (-(m:Int))
  let right := fun j : Nat=>x a ((j+1:Nat):Int)
  change 17*n+4*(tally left (a+1)+tally right a)≤17*a+48
  have na : n≤a := by have h:=single_seed_bound x law seed a n run; omega
  by_cases empty : n=0
  · have l:=tally_extend left 0 (a+1) (by omega)
    have r:=tally_extend right 0 a (by omega)
    change tally left (a+1)+0≤0+(a+1) at l
    change tally right a+0≤0+a at r
    omega
  obtain ⟨d,da,front⟩:=first_on (fun j : Nat=>x a (j:Int)) a (edges x law seed a).2
  have hd : 0<d := by
    by_contra e
    have eq : d=0 := by omega
    have on:=front.2
    have off:=run 0 (by omega)
    simp [eq] at on
    simp only [Nat.add_zero] at off
    rw [off] at on
    contradiction
  have rz : tally right (d-1)=0 := by
    apply tally_zero
    intro j hj
    exact front.1 (j+1) (by omega)
  have rc := tally_extend right (d-1) a (by omega)
  have lext := tally_extend left n (a+1) (by omega)
  have start (m : Nat) (mn : m<n) : left m=pattern d (m+1) :=
    forced_initial x law hd front run m mn
  by_cases dn : d<n
  · have low:=early_left left d n start dn
    have geom:=front_run_bound x law seed a d n hd front run
    omega
  · have lz : tally left n=0 := by
      apply tally_zero
      intro j hj
      rw [start j hj]
      simp [pattern,show j≠d by omega,show ¬d<j by omega]
    omega
end Rule30WhitePopulation
#print axioms Rule30WhitePopulation.early_left
#print axioms Rule30WhitePopulation.white_run_population
