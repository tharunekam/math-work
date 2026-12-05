import CycleTransport
import PrimeFiber

/-! A loopless quadrilateral-free graph whose adjacency commutes with a cyclic
neighbor relation on an odd vertex set has degree at most two. -/
namespace Ramsey552.CyclicDegree
open EdgePentagons RegularOrders PrimeFiber CycleTransport

private theorem wrap_val {n : Nat} (pos : 0<n) (z : Int) :
    ((residue pos z).val:Int)=z%n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem wraps {n : Nat} (pos : 0<n) (a b : Int) :
    residue pos a=residue pos b ↔ (n:Int)∣a-b := by
  constructor
  · intro eq
    have e : a%n=b%n := by rw [←wrap_val pos a,←wrap_val pos b,eq]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  · intro h
    have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
    apply Fin.ext
    have ra := wrap_val pos a;have rb := wrap_val pos b
    omega

private theorem wrap_fin {n : Nat} (pos : 0<n) (a : Fin n) : residue pos (a.val:Int)=a := by
  apply Fin.ext
  have e := wrap_val pos (a.val:Int)
  rw [Int.emod_eq_of_lt (by omega) (by have := a.isLt;omega)] at e
  omega

noncomputable def table {n : Nat} (pos : 0<n) (G : Graph (Fin n)) (x y : Int) : Int := by
  classical exact if G.adj (residue pos x) (residue pos y) then 1 else 0

private theorem translated (B : Table) (unit : ∀x y,B (x+1) (y+1)=B x y) (x y z : Int) :
    B (x+z) (y+z)=B x y := by
  have step (a b : Int) (m : Nat) : B (a+(m:Int)) (b+(m:Int))=B a b := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Int.natCast_succ,←Int.add_assoc,←Int.add_assoc,unit,ih]
  by_cases nonneg : 0≤z
  · simpa only [Int.toNat_of_nonneg nonneg] using step x y z.toNat
  · have shift := step (x+z) (y+z) (-z).toNat
    rw [Int.toNat_of_nonneg (by omega),show x+z+(-z)=x by omega,
      show y+z+(-z)=y by omega] at shift
    exact shift.symm

theorem degree_bound {n k : Nat} (pos : 0<n) (odd : n%2=1) (G : Graph (Fin n))
    (regular : Degree G k) (wave : ShiftComm (table pos G) 1) : k≤2 := by
  classical
  let A := table pos G
  have dia (x : Int) : A x x=0 := by simp [A,table,G.loopless]
  have per (x y : Int) : A x (y+n)=A x y := by
    have e := (wraps pos (y+n) y).mpr (show (n:Int) ∣ y+n-y from ⟨1,by grind⟩)
    simp [A,table,e]
  have sym (x y : Int) : A x y=A y x := by
    unfold A table
    by_cases h : G.adj (residue pos x) (residue pos y)
    · simp [h,G.symm h]
    · have h' : ¬G.adj (residue pos y) (residue pos x) := fun e=>h (G.symm e)
      rw [if_neg h,if_neg h']
  have step := diagonal A wave dia odd per sym
  have shift {x y : Int} (z : Int) (h : G.adj (residue pos x) (residue pos y)) :
      G.adj (residue pos (x+z)) (residue pos (y+z)) := by
    have e := translated A step x y z
    by_cases yes : G.adj (residue pos (x+z)) (residue pos (y+z))
    · exact yes
    · simp [A,table,h,yes] at e
  let origin : Fin n := residue pos 0
  have opposites {u v : Fin n} (au : G.adj origin u) (av : G.adj origin v) (diff : u≠v) :
      (n:Int) ∣ (u.val:Int)+v.val := by
    have left : G.adj (residue pos ((u.val:Int)+v.val)) (residue pos (v.val:Int)) := by
      have h := shift (x:=(u.val:Int)) (y:=0) (v.val:Int) (by
        rw [wrap_fin];exact G.symm au)
      simpa using h
    have right : G.adj (residue pos ((u.val:Int)+v.val)) (residue pos (u.val:Int)) := by
      have h := shift (x:=(v.val:Int)) (y:=0) (u.val:Int) (by
        rw [wrap_fin];exact G.symm av)
      simpa [Int.add_comm] using h
    rw [wrap_fin] at left right
    have same : residue pos ((u.val:Int)+v.val)=origin := by
      by_cases eq : residue pos ((u.val:Int)+v.val)=origin
      · exact eq
      · exact (diff (G.unique eq right au left av)).elim
    simpa using (wraps pos ((u.val:Int)+v.val) 0).mp same
  by_cases ok : k≤2
  · exact ok
  · obtain ⟨f,inj,onto⟩ := regular origin
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,by omega⟩
    let l : Fin k := ⟨2,by omega⟩
    have neighbor (a : Fin k) := (onto (f a)).mpr ⟨a,rfl⟩
    have ij : f i≠f j := by intro e;have h:=congrArg Fin.val (inj i j e);change 0=1 at h;omega
    have il : f i≠f l := by intro e;have h:=congrArg Fin.val (inj i l e);change 0=2 at h;omega
    have pair := opposites (neighbor i) (neighbor j) ij
    have pair' := opposites (neighbor i) (neighbor l) il
    have dv := Int.dvd_sub pair pair'
    have eq : residue pos ((f j).val:Int)=residue pos ((f l).val:Int) := by
      apply (wraps pos _ _).mpr
      have algebra : ((f i).val:Int)+(f j).val-(((f i).val:Int)+(f l).val)=
          ((f j).val:Int)-(f l).val := by omega
      rwa [algebra] at dv
    rw [wrap_fin,wrap_fin] at eq
    have h := congrArg Fin.val (inj j l eq)
    change 1=2 at h;omega

#print axioms degree_bound
end Ramsey552.CyclicDegree
