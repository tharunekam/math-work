import MaskOperators
import LeaveMatrix

/-! The zero-codegree leave of an 8-regular, C4-free graph of order 101
cannot be the 22nd cycle power in any cyclic labeling. -/
namespace Ramsey552.Power101
open EdgePentagons RegularOrders PrimeFiber HostDeletion LeaveMatrix
open TernaryShifts MaskOperators

abbrev at101 (x : Int) : Fin 101 := residue (by decide : 0<101) x

/-- Equality of the leave adjacency matrix with the sum of the 44 shift
matrices at displacements 1,...,22,79,...,100 modulo 101. -/
def Power22 (G : Graph (Fin 101)) : Prop :=
  ∀x : Int, ∀z : Fin 101,entry G (at101 x) z=
    ((initial.map (fun t=>at101 (x+t))).count z : Nat)

private theorem counts {n : Nat} (s : List (Fin n)) (f : Fin n→Int) :
    sumF (fun z=>(s.count z:Int)*f z)=(s.map f).sum := by
  induction s with
  | nil =>
    have zero := sum_left_mul (n:=n) 0 (fun _=>0)
    simp_all
  | cons a s ih =>
    have pt (z : Fin n) : ((a::s).count z:Int)*f z=
        (if z=a then f a else 0)+(s.count z:Int)*f z := by
      by_cases e:z=a
      · subst z;simp [Int.add_mul,Int.add_comm]
      · have h : a≠z := Ne.symm e
        simp [e,h]
    simp only [pt,sum_add,marker,ih,List.map_cons,List.sum_cons]

private theorem evaluation (G : Graph (Fin 101)) (power : Power22 G) (x : Int) (f : Fin 101→Int) :
    sumF (fun z=>entry G (at101 x) z*f z)=act initial (fun t=>f (at101 t)) x := by
  have coefficient (z : Fin 101) := power x z
  simp only [coefficient,counts,List.map_map]
  have val (s : List Int) : (s.map (f ∘ (fun t=>at101 (x+t)))).sum=act s (fun t=>f (at101 t)) x := by
    induction s with
    | nil => rfl
    | cons a s ih => simp only [List.map_cons,List.sum_cons,Function.comp_apply,act,ih]
  exact val initial

noncomputable abbrev table (G : Graph (Fin 101)) := CyclicDegree.table (by decide : 0<101) G

theorem periodic (G : Graph (Fin 101)) : Period (table G) := by
  have cap (x z : Int) : at101 (x+z%101)=at101 (x+z) := by
    apply Fin.ext
    change ((x+z%101)%101).toNat=((x+z)%101).toNat
    rw [Int.add_emod,Int.emod_emod];rw [←Int.add_emod]
  intro x y z
  change (inc G (at101 (x+z%101)) (at101 y)=inc G (at101 (x+z)) (at101 y)) ∧
    (inc G (at101 x) (at101 (y+z%101))=inc G (at101 x) (at101 (y+z)))
  rw [cap,cap];exact ⟨rfl,rfl⟩

theorem commutation {k : Nat} (G : Graph (Fin 101)) (reg : Degree G k) (power : Power22 G) :
    commutes initial (table G) := by
  intro x y
  have eq := commute G reg (at101 x) (at101 y)
  unfold mul at eq
  have tr (z : Fin 101) : inc G (at101 x) z*entry G z (at101 y)=
      entry G (at101 y) z*inc G (at101 x) z := by
    have es : entry G z (at101 y)=entry G (at101 y) z := by unfold entry;rw [leave_sym]
    rw [es,Int.mul_comm]
  simp only [tr] at eq
  rw [evaluation G power y (fun z=>inc G (at101 x) z),
    evaluation G power x (fun z=>inc G z (at101 y))] at eq
  exact congrArg (fun w:Int=>w%3) eq.symm
#print axioms commutation
end Ramsey552.Power101
