module

prelude
public import CoreFibModOccupancy
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core.FibModPeriod.SquareShell
open A154258.ResidueCertificate.Core.FibModPeriod

/-- The eligible shifts of size at most y. The explicit lower bound is
satisfied by each shift with its two indices at least two. -/
noncomputable def shifts (y : Nat) : List Nat := by
  classical exact (List.range (y+1)).filter (fun h => decide (2≤h ∧ Eligible h))

theorem mem_shifts (h y : Nat) : h∈shifts y ↔ h≤y ∧ 2≤h ∧ Eligible h := by
  classical
  simp only [shifts,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

theorem nodup_shifts (y : Nat) : (shifts y).Nodup := by
  classical
  unfold shifts
  exact List.Pairwise.filter _ List.nodup_range

def cap (X p : Nat) : Nat := min (2*p) (X-p*p)

noncomputable def fiber (X p : Nat) : List Nat :=
  (shifts (cap X p)).map (fun h=>p*p+h)

theorem shell_identity (p : Nat) : (p+1)*(p+1)=p*p+2*p+1 := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

theorem mem_fiber (X p n : Nat) : n∈fiber X p ↔
    n≤X ∧ p*p+2≤n ∧ n<(p+1)*(p+1) ∧ Eligible (n-p*p) := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
    obtain ⟨le,lo,el⟩:=(mem_shifts ..).1 hu
    change u≤min (2*p) (X-p*p) at le
    have va' : u≤2*p := Nat.le_trans le (Nat.min_le_left ..)
    have vb' : u≤X-p*p := Nat.le_trans le (Nat.min_le_right ..)
    have se:=shell_identity p
    exact ⟨by omega,by omega,by omega,by simpa using el⟩
  · intro ⟨hi,lo,top,el⟩
    refine List.mem_map.mpr ⟨n-p*p,(mem_shifts ..).2 ⟨?_,by omega,el⟩,by omega⟩
    apply Nat.le_min.mpr
    have se:=shell_identity p
    exact ⟨by omega,by omega⟩

theorem unique_shell {p q n : Nat} (hp : p*p≤n ∧ n<(p+1)*(p+1))
    (hq : q*q≤n ∧ n<(q+1)*(q+1)) : p=q := by
  rcases Nat.lt_trichotomy p q with lo|eq|hi
  · have z:=Nat.mul_le_mul (show p+1≤q by omega) (show p+1≤q by omega)
    omega
  · exact eq
  · have z:=Nat.mul_le_mul (show q+1≤p by omega) (show q+1≤p by omega)
    omega

theorem nodup_fiber (X p : Nat) : (fiber X p).Nodup := by
  apply List.pairwise_map.mpr
  exact (nodup_shifts _).imp (by intro a b ne eq;exact ne (by omega))

/-- For the list of odd primes p with p²≤X, this is the exact exceptional set
through X. Its size can be counted independently in the disjoint shells. -/
noncomputable def exceptional (X : Nat) (ps : List Nat) : List Nat := ps.flatMap (fiber X)

theorem mem_exceptional (X n : Nat) (ps : List Nat) : n∈exceptional X ps ↔
    ∃ p∈ps, n≤X ∧ p*p+2≤n ∧ n<(p+1)*(p+1) ∧ Eligible (n-p*p) := by
  simp only [exceptional,List.mem_flatMap,mem_fiber]

theorem nodup_exceptional (X : Nat) (ps : List Nat) (hp : ps.Nodup) :
    (exceptional X ps).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun p _ => nodup_fiber X p, hp.imp ?_⟩
  intro p q ne x hx y hy eq
  subst y
  obtain ⟨_,a,b,_⟩:=(mem_fiber ..).1 hx
  obtain ⟨_,c,d,_⟩:=(mem_fiber ..).1 hy
  exact ne (unique_shell ⟨by omega,b⟩ ⟨by omega,d⟩)

theorem exact_count (X : Nat) (ps : List Nat) :
    (exceptional X ps).length=(ps.map (fun p=>(shifts (cap X p)).length)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (fiber X p ++ exceptional X ps).length=_
    rw [List.length_append,ih]
    simp only [fiber,List.length_map,List.map_cons,List.sum_cons]

theorem fiber_bound (X p k : Nat) (hk : 0<k) (short : cap X p-1≤fib (6*k)) :
    (fiber X p).length≤24*k*k-13*k := by
  rw [fiber,List.length_map]
  apply uniform_occupancy k 2 (cap X p-1) hk short _ (nodup_shifts _)
  intro a ha
  obtain ⟨hi,lo,el⟩:=(mem_shifts ..).1 ha
  exact ⟨lo,by omega,el⟩

theorem exceptional_bound (X : Nat) (ps : List Nat) (k : Nat→Nat)
    (hk : ∀p∈ps, 0<k p ∧ cap X p-1≤fib (6*k p)) :
    (exceptional X ps).length≤(ps.map (fun p=>24*k p*k p-13*k p)).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have h:=hk p (by simp)
    have a:=fiber_bound X p (k p) h.1 h.2
    have b:=ih (fun q hq=>hk q (List.mem_cons_of_mem _ hq))
    change (fiber X p ++ exceptional X ps).length≤_
    simp only [List.length_append,List.map_cons,List.sum_cons]
    omega

#print axioms mem_exceptional
#print axioms nodup_exceptional
#print axioms exact_count
#print axioms exceptional_bound
end A154258.ResidueCertificate.Core.FibModPeriod.SquareShell
