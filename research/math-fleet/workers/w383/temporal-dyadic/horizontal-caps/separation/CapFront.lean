prelude
import HorizontalCaps

namespace Rule30CapFront
open Rule30BlackWitness (Orbit Law)
open Rule30HorizontalCaps (White Cap)

def evolve (row : Int→Bool) : Orbit
  | 0 => row
  | t+1 => fun z => evolve row t (z-1) ^^ (evolve row t z || evolve row t (z+1))

private theorem evolution (row : Int→Bool) : Law (evolve row) := by
  intro t z
  rfl

private theorem least_hit (f : Nat→Bool) (n : Nat) (hit : ∃i : Nat,i≤n ∧ f i=true) :
    ∃j : Nat,j≤n ∧ f j=true ∧ ∀i : Nat,i<j → f i=false := by
  induction n with
  | zero =>
    obtain ⟨i,b,on⟩:=hit
    have eq : i=0:=by omega
    exact ⟨0,Nat.le_refl _,eq ▸ on,fun i h=>False.elim (by omega)⟩
  | succ n ih =>
    by_cases old : ∃i : Nat,i≤n ∧ f i=true
    · obtain ⟨j,b,on,earlier⟩:=ih old
      exact ⟨j,by omega,on,earlier⟩
    · obtain ⟨i,b,on⟩:=hit
      have eq : i=n+1:=by
        apply Classical.byContradiction
        intro hn
        exact old ⟨i,by omega,on⟩
      refine ⟨n+1,Nat.le_refl _,eq ▸ on,?_⟩
      intro k lt
      cases v : f k with
      | false => rfl
      | true => exact False.elim (old ⟨k,by omega,v⟩)

/-- Agreement on a right half line at two time origins propagates with
the maximal speed one. The two spatial coordinates may use different origins. -/
theorem agree_right (x y : Orbit) (hx : Law x) (hy : Law y) (a b : Nat)
    (L r : Int) (initial : ∀z : Int,L≤z → x a z=y b (z-r)) (d : Nat) :
    ∀z : Int,L+(d:Int)≤z → x (a+d) z=y (b+d) (z-r) := by
  induction d with
  | zero =>
    intro z bound
    exact initial z (by omega)
  | succ d ih =>
    intro z bound
    rw [Nat.add_succ,Nat.add_succ,hx,hy,
      ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega),
      show z-1-r=z-r-1 by omega,show z+1-r=z-r+1 by omega]

/-- The cap parameters h,k are one less than the corresponding physical
heights. The surplus e counts ticks between the end of the first forced
white interval and the age of the second cap. -/
theorem right_half_witness (x : Orbit) (law : Law x) (a h e k : Nat)
    (first : Cap x a 0 h) (second : Cap x (a+(h+1)+e) 0 k) (room : e+1≤k) :
    ∃y : Orbit,Law y ∧ y 0 0=true ∧ (∀z : Int,z<0 → y 0 z=false) ∧
      ∃q : Nat,q<2*e ∧ ∀j : Nat,j<k-e →
        y (h+e) ((q:Int)+(j:Int)-((h+e:Nat):Int))=true := by
  have white : White x (a+1) 0 h :=
    (Rule30HorizontalCaps.one_step x law a 0 h).2 (Or.inr first)
  have equalAge : a+(h+1)+e=a+1+(h+e):=by omega
  have east := second.1 (e:Int) (by omega) (by omega)
  rw [equalAge] at east
  obtain ⟨w,wl,wu,wb⟩:=Rule30BlackWitness.past x law (a+1) (h+e) (e:Int) east
  have wh : (h:Int)+1≤w := by
    apply Classical.byContradiction
    intro no
    exact Bool.noConfusion (wb.symm.trans (white w (by omega) (by omega)))
  let f:=fun i : Nat=>x (a+1) ((h:Int)+1+(i:Int))
  let n:=(w-(h:Int)-1).toNat
  have coord : (h:Int)+1+(n:Int)=w:=by dsimp [n]; omega
  have fn : f n=true:=by simpa only [f,coord] using wb
  obtain ⟨i,inRange,ir,prior⟩:=least_hit f n ⟨n,Nat.le_refl _,fn⟩
  let r:=(h:Int)+1+(i:Int)
  have rh : (h:Int)+1≤r:=by dsimp [r]; omega
  have rw' : r≤w:=by dsimp [r]; omega
  have empty (z : Int) (lo : -(h:Int)≤z) (hi : z<r) : x (a+1) z=false := by
    by_cases small : z≤(h:Int)
    · exact white z (by omega) (by omega)
    · let t:=(z-(h:Int)-1).toNat
      have index : (h:Int)+1+(t:Int)=z:=by dsimp [t]; omega
      have before : t<i:=by dsimp [r] at hi; omega
      have prev:=prior t before
      change x (a+1) ((h:Int)+1+(t:Int))=false at prev
      rwa [index] at prev
  let row:=fun z : Int=>if z<0 then false else x (a+1) (r+z)
  let y:=evolve row
  have hy : Law y:=evolution row
  have anchor : y 0 0=true:=by
    change (if (0:Int)<0 then false else x (a+1) (r+0))=true
    simpa [f,r] using ir
  have left (z:Int) (hz:z<0) : y 0 z=false:=by
    change (if z<0 then false else x (a+1) (r+z))=false
    rw [if_pos hz]
  have init (z:Int) (lo:-(h:Int)≤z) : x (a+1) z=y 0 (z-r) := by
    change x (a+1) z=(if z-r<0 then false else x (a+1) (r+(z-r)))
    by_cases below:z-r<0
    · rw [if_pos below]
      exact empty z lo (by omega)
    · rw [if_neg below,show r+(z-r)=z by omega]
  let q:=((e:Int)+((h+e:Nat):Int)-r).toNat
  have qc : (q:Int)=(e:Int)+((h+e:Nat):Int)-r:=by dsimp [q]; omega
  refine ⟨y,hy,anchor,left,q,by omega,?_⟩
  intro j jj
  let z:=(e:Int)+(j:Int)
  have dark:=second.1 z (by dsimp [z]; omega) (by dsimp [z]; omega)
  have same:=agree_right x y law hy (a+1) 0 (-(h:Int)) r init (h+e) z (by dsimp [z]; omega)
  rw [equalAge,same] at dark
  have index : z-r=(q:Int)+(j:Int)-((h+e:Nat):Int):=by dsimp [z]; omega
  simpa only [Nat.zero_add,index] using dark

end Rule30CapFront
#print axioms Rule30CapFront.agree_right
#print axioms Rule30CapFront.right_half_witness
