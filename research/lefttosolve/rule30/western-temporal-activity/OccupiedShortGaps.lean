prelude
import Init.Data.List.OfFn
import Init.Data.List.Nat.Pairwise
import Init.Data.List.Perm
import SpatialShortGaps
import BlackSingleton

namespace Rule30OccupiedGaps
open Rule30BlackPacking (Site Box radius)
open Rule30SharpFlipTransfer (Orbit Law bit)
open Rule30SpatialGaps (blacks pairs box)
open Rule30WindowSum (total)

private def column (x : Orbit) (a : Nat) (z : Int) : Nat → List Site
  | 0 => []
  | n+1 => if x (a+n) z then ⟨a+n,z⟩ :: column x a z n else column x a z n

private def window (x : Orbit) (a n : Nat) (w : Int) : Nat → List Site
  | 0 => []
  | L+1 => column x a (w+(L:Int)) n ++ window x a n w L

private theorem column_length (x : Orbit) (a n : Nat) (z : Int) :
    (column x a z n).length=blacks x a n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (column x a z (n+1)).length=blacks x a n z+bit (x (a+n) z)
    cases h : x (a+n) z <;> simp [column,h,ih,bit,Nat.add_comm]

private theorem window_length (x : Orbit) (a n : Nat) (w : Int) (L : Nat) :
    (window x a n w L).length=box (blacks x a n) w L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    change (window x a n w (L+1)).length=box (blacks x a n) w L+blacks x a n (w+(L:Int))
    simp only [window,List.length_append,column_length,ih,Nat.add_comm]

private theorem column_mem (x : Orbit) (a n : Nat) (z : Int) (i : Nat)
    (hi : i<n) (hit : x (a+i) z=true) : (⟨a+i,z⟩ : Site) ∈ column x a z n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : i=n
    · subst i
      simp [column,hit]
    · have old:=ih (by omega)
      cases h : x (a+n) z <;> simp [column,h,old]

private theorem window_mem (x : Orbit) (a n : Nat) (w : Int) (L : Nat) (q : Site)
    (time : a≤q.time ∧ q.time<a+n) (space : w≤q.pos ∧ q.pos<w+(L:Int))
    (hit : x q.time q.pos=true) : q ∈ window x a n w L := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases last : q.pos=w+(L:Int)
    · apply List.mem_append_left
      have t := column_mem x a n (w+(L:Int)) (q.time-a) (by omega) (by
        simpa only [show a+(q.time-a)=q.time by omega,←last] using hit)
      simpa only [show a+(q.time-a)=q.time by omega,←last] using t
    · exact List.mem_append_right _ (ih (by omega))

theorem injection_count (x : Orbit) (a n : Nat) (w : Int) (L K : Nat) (f : Nat→Site)
    (inside : ∀i, i<K → a≤(f i).time ∧ (f i).time<a+n ∧
      w≤(f i).pos ∧ (f i).pos<w+(L:Int) ∧ x (f i).time (f i).pos=true)
    (inject : ∀i,i<K → ∀j,j<K → f i=f j → i=j) :
    K ≤ box (blacks x a n) w L := by
  let witnesses:=List.ofFn (fun i : Fin K=>f i.val)
  have nodup : witnesses.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have bounds : i<K ∧ j<K := by simpa only [witnesses,List.length_ofFn] using And.intro hi hj
    have equal : f i=f j := by simpa only [witnesses,List.getElem_ofFn] using eq
    have same:=inject i bounds.1 j bounds.2 equal
    omega
  have subset : witnesses ⊆ window x a n w L := by
    intro y hy
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp hy
    obtain ⟨t0,t1,z0,z1,one⟩:=inside i.val i.isLt
    rw [←eq]
    exact window_mem x a n w L _ ⟨t0,t1⟩ ⟨z0,z1⟩ one
  have enough:=nodup.length_le_of_subset subset
  simpa only [witnesses,List.length_ofFn,window_length] using enough

/-- Every occupied center of sufficient age has at least 4^k black space-time
sites in its radius-(3^k-1) square, with an explicit rectangular counting function. -/
theorem occupied_population (x : Orbit) (law : Law x) (k : Nat) (p : Site)
    (old : radius k≤p.time) (hit : x p.time p.pos=true) :
    4^k ≤ box (blacks x (p.time-radius k) (2*radius k+1)) (p.pos-(radius k:Int)) (2*radius k+1) := by
  obtain ⟨f,inside,inject⟩:=Rule30BlackPacking.black_square x law k p old hit
  apply injection_count _ _ _ _ _ _ f _ inject
  intro i hi
  obtain ⟨one,t0,t1,z0,z1⟩:=inside i hi
  exact ⟨by omega,by omega,z0,by omega,one⟩

/-- Uniform lower bounds for short temporal returns in every occupied spacetime square. -/
theorem occupied_short_returns (x : Orbit) (law : Law x) (k : Nat) (p : Site)
    (old : radius k≤p.time) (hit : x p.time p.pos=true) :
    let L:=2*radius k+1
    let a:=p.time-radius k
    let w:=p.pos-(radius k:Int)
    4^k ≤ 3*box (pairs x 8 a L) w L+7*L ∧ 4^k ≤ 4*box (pairs x 7 a L) w L+7*L := by
  dsimp only
  have pop:=occupied_population x law k p old hit
  have bounds:=Rule30SpatialGaps.rectangle x law (p.time-radius k) (2*radius k+1) (2*radius k+1)
    (p.pos-(radius k:Int))
  omega

end Rule30OccupiedGaps
#print axioms Rule30OccupiedGaps.occupied_population
#print axioms Rule30OccupiedGaps.occupied_short_returns
