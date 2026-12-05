import PrimeSquareRigidity
import PrimeCyclicGraph
import LeaveMatrix

/-! A positive-degree regular quadrilateral-free graph on an odd prime number of
vertices cannot have a circulant zero-codegree leave unless its degree is at most two. -/
namespace Ramsey552.PrimeLeaveRigidity
open Lean.Grind EdgePentagons RegularOrders HostDeletion
variable {p:Nat} [NeZero p]

private theorem sums {I : Type} (t : List I) (f : I→Int) :
    PivotTrace.total t f=(t.map f).sum := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [PivotTrace.total,ih]

private theorem nat_sum (n : Nat) (g : Nat→Int) :
    CutIncidence.total n g=((List.range n).map g).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [CutIncidence.total,ih,List.range_succ,List.sum_append]

private theorem native {n : Nat} (g : Fin n→Int) :
    PivotTrace.total (List.finRange n) g=sumF g := by
  let h (i : Nat) := if hi:i<n then g ⟨i,hi⟩ else 0
  have eq : (List.finRange n).map g=(List.range n).map h := by
    apply List.ext_getElem (by simp)
    intro i hi hj;have bound:i<n := by simpa using hi
    simp [h,bound]
  rw [sums,eq,←nat_sum]
  rfl

local instance : IntCast (Fin p) := Ring.intCast

private theorem lift_sum {I:Type} (t:List I) (f:I→Int) :
    Int.cast (R:=Fin p) (PivotTrace.total t f)=PivotTrace.total t (fun i=>Int.cast (R:=Fin p) (f i)) := by
  induction t with
  | nil => exact Ring.intCast_zero
  | cons i t ih => simp only [PivotTrace.total,Ring.intCast_add,ih]

theorem degree_lt {k:Nat} (G:Graph (Fin p)) (reg:Degree G k) : k<p := by
  obtain ⟨f,inj,cover⟩:=reg 0
  have missing : (0:Fin p)∉(List.finRange k).map f := by
    intro h;obtain ⟨i,_,eq⟩:=List.mem_map.mp h
    exact G.loopless 0 ((cover 0).mpr ⟨i,eq⟩)
  have nd:((List.finRange k).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq=>ne (inj _ _ eq)))
  have bounds:=(List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset
    (l₂:=List.finRange p) (fun {_} _=>List.mem_finRange _)
  simp at bounds;omega

def CyclicLeave (G:Graph (Fin p)) : Prop :=
  ∀i j s,LeaveMatrix.Leave G (i+s) (j+s) ↔ LeaveMatrix.Leave G i j

theorem degree_bound {k:Nat} (big:2<p) (odd:p%2=1) (prime:PrimeRuler.PrimeDivisor p)
    (G:Graph (Fin p)) (reg:Degree G k) (cy: CyclicLeave G) : k≤2 := by
  classical
  by_cases pos:k=0
  · omega
  let t:=List.finRange p
  let A:PivotTrace.Matrix (Fin p) (Fin p):=fun i j=>Int.cast (inc G i j)
  let kk:Fin p:=OfNat.ofNat k
  have klt:=degree_lt G reg
  have nz:kk≠0:=by
    intro eq;have e:=congrArg Fin.val eq
    change k%p=0%p at e;rw [Nat.mod_eq_of_lt klt,Nat.zero_mod] at e;omega
  have cols (j:Fin p):PivotTrace.total t (fun i=>A i j)=kk := by
    change PivotTrace.total t (fun i=>Int.cast (R:=Fin p) (inc G i j))=kk
    rw [←lift_sum,native]
    have sym:(fun i=>inc G i j)=(fun i=>inc G j i):=funext (fun i=>LeaveMatrix.inc_symmetric G i j)
    rw [sym]
    have deg:=HostDegrees.degree_fin G reg j
    change sumF (fun i=>inc G j i)=(k:Int) at deg
    rw [deg];exact Ring.intCast_ofNat k
  have loop (i:Fin p):A i i=0 := by
    change Int.cast (R:=Fin p) (inc G i i)=0
    simp [inc,G.loopless,Ring.intCast_zero]
  have square (i j:Fin p) : PivotTrace.mul t A A i j=Int.cast (R:=Fin p) (LeaveMatrix.mul (inc G) (inc G) i j) := by
    change PivotTrace.total t (fun u=>Int.cast (R:=Fin p) (inc G i u)*Int.cast (R:=Fin p) (inc G u j))=_
    simp only [←Ring.intCast_mul,←lift_sum];apply congrArg (Int.cast (R:=Fin p));exact native _
  have circ:PrimeCirculantPower.Circulant (PivotTrace.mul t A A):=by
    intro i j s;rw [square,square]
    apply congrArg (Int.cast (R:=Fin p))
    have a:=LeaveMatrix.identity G reg (i+s) (j+s)
    have b:=LeaveMatrix.identity G reg i j
    have eq:i+s=j+s ↔ i=j := by constructor <;> intro h <;> grind +ring
    have entry:LeaveMatrix.entry G (i+s) (j+s)=LeaveMatrix.entry G i j:=by simp only [LeaveMatrix.entry,cy i j s]
    simp only [entry,eq] at a;omega
  have cyclic:=PrimeSquareRigidity.square_root big odd prime A kk nz cols loop circ
  apply PrimeCyclicGraph.degree_bound G reg
  intro i j s yes
  have val:=cyclic i j s
  change Int.cast (R:=Fin p) (inc G (i+s) (j+s))=Int.cast (R:=Fin p) (inc G i j) at val
  apply Classical.byContradiction;intro absent
  simp [inc,absent,yes,Ring.intCast_zero,Ring.intCast_one] at val
  omega

#print axioms degree_bound
end Ramsey552.PrimeLeaveRigidity
