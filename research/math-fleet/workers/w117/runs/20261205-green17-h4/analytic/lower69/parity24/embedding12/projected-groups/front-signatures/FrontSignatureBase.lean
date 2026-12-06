import Catalogue26
import Mask15Final
import CornerTree
import BoundaryParities

/-! Two sparse parity profiles need only their signatures on fifteen original blue progressions. -/
namespace Green17FrontSignatures
open Green17Embed12 Green17Embed12.Catalogue Green17Signature15
open Green17Embed12.TreeCertificate Green17Projected.Registry

structure Entry where
  points : List Nat
  directEven : Nat
  directOdd : Nat
  reverseEven : Nat
  reverseOdd : Nat

def family (e : Nat) := if e=0 then evenMasks else oddMasks
def paint (p : List Nat) (i : Nat) : Bool := decide (i∈p)
def supports (p : List Nat) (e mask : Nat) : Bool :=
  (family e).contains mask && (List.finRange 15).all (fun i=> !(hit (paint p) e i) || mask.testBit i.val)
def bothEnds (p : List Nat) (e : Nat) : Bool :=
  (p.any (fun i=>decide (2*i+e<17))) && (p.any fun i=>decide (261≤2*i+e ∧ 2*i+e<278))
def oddCorner : List Nat := [7,23,32,45,46,62,75,84,91,108,113,130]
def Valid (x : Entry) : Prop :=
  supports x.points 0 x.directEven=true ∧ supports x.points 1 x.directOdd=true ∧
  supports (mirror x.points) 0 x.reverseEven=true ∧ supports (mirror x.points) 1 x.reverseOdd=true ∧
  (bothEnds x.points 0=true → x.points=cornerPoints) ∧ (bothEnds x.points 1=true → x.points=oddCorner)

instance (x : Entry) : Decidable (Valid x) := by unfold Valid; infer_instance

def Front (g : Nat → Bool) : Prop := ∃i : Nat,i<9 ∧ g i=true
def Back (g : Nat → Bool) : Prop := ∃i : Nat,i<139 ∧ 139≤i+9 ∧ g i=true
def rev (g : Nat → Bool) (i : Nat) := g (138-i)
def Classifies (xs : List Entry) := ∀g : Nat → Bool, Local g → population g 139=12 → g 138=false →
  Front g → ∃x∈xs,Identifies g x.points

private theorem local_rev {g : Nat → Bool} (loc : Local g) : Local (rev g) where
  free a d dp room red mid last := by
    apply loc.free (138-(a+2*d)) d dp (by omega) last
    · simpa only [rev,show 138-(a+2*d)+d=138-(a+d) by omega] using mid
    · simpa only [rev,show 138-(a+2*d)+2*d=138-a by omega] using red
  hit a d dp room := by
    obtain ⟨j,jb,red⟩:=loc.hit (138-(a+16*d)) d dp (by omega)
    have le:=Nat.mul_le_mul_right d (show j≤16 by omega)
    have mul:=Nat.sub_mul 16 j d
    exact ⟨16-j,by omega,by simpa only [rev,show 138-(a+(16-j)*d)=138-(a+16*d)+j*d by omega] using red⟩

private theorem tail_count (g : Nat → Bool) (n : Nat) :
   population (fun i=>g (i+1)) n+(if g 0 then 1 else 0)=population g (n+1) := by
  induction n with
  | zero => simp [population]
  | succ n ih =>
    change (population (fun i=>g (i+1)) n+(if g (n+1) then 1 else 0))+
      (if g 0 then 1 else 0)=population g (n+1)+(if g (n+1) then 1 else 0)
    omega

private theorem reverse_count (g : Nat → Bool) (n : Nat) :
    population (fun i=>g (n-1-i)) n=population g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have same : (fun i : Nat=>g (n+1-1-(i+1)))=(fun i : Nat=>g (n-1-i)) := by
      funext i
      congr 1
      omega
    calc
      _ = population (fun i=>g (n+1-1-(i+1))) n+(if g (n+1-1-0) then 1 else 0) :=
        (tail_count (fun i=>g (n+1-1-i)) n).symm
      _ = _ := by rw [same,ih] <;> rfl

private theorem covered (g : Nat → Bool) (p : List Nat) {e m : Nat}
    (shape : Identifies g p) (ok : supports p e m=true) : ∃m∈family e,Below g e m := by
  obtain ⟨inFam,works⟩:=Bool.and_eq_true_iff.mp ok
  refine ⟨m,by simpa using inFam,?_⟩
  intro i h
  have source := List.all_eq_true.mp works i (by simp)
  have imp : hit (paint p) e i=true := by
    obtain ⟨j,mem,bit⟩:=List.any_eq_true.mp h
    have bound:=List.mem_range.mp mem
    have lim:=rows_fit i
    have mul:=Nat.mul_le_mul_right (row i).2 (show j≤16 by omega)
    have room : ((row i).1+j*(row i).2)/2<139 := by omega
    apply List.any_eq_true.mpr
    exact ⟨j,mem,by simpa only [paint,←shape _ room] using bit⟩
  simpa only [imp,Bool.not_true,Bool.false_or] using source

private theorem reflected_shape {g : Nat → Bool} {p : List Nat} (h : Identifies (rev g) p) :
    Identifies g (mirror p) := by
  intro i fit
  have old:=h (138-i) (by omega)
  have inside : i∈mirror p ↔ 138-i∈p := by
    simpa only [show 138-(138-i)=i by omega] using mirror_mem p (138-i) (by omega)
  simpa only [rev,show 138-(138-i)=i by omega,inside] using old

theorem cap_from_boundary {xs : List Entry} (known : ∀x∈xs,Valid x) (cls : Classifies xs)
    (g : Nat → Bool) (loc : Local g) (sparse : population g 139=12) (endBlue : g 138=false)
    (e : Nat) (side : e=0 ∨ e=1) (edge : Front g ∨ Back g) :
    ∃m∈family e,Below g e m := by
  by_cases front : Front g
  · obtain ⟨x,mem,shape⟩:=cls g loc sparse endBlue front
    obtain ⟨ev,od,_,_,_,_⟩:=known x mem
    rcases side with rfl|rfl
    · exact covered g x.points shape ev
    · exact covered g x.points shape od
  · obtain ⟨i,fit,close,red⟩:=edge.resolve_left front
    have left : g 0=false := by
      cases h:g 0
      · rfl
      · exact (front ⟨0,by decide,h⟩).elim
    have reflected : Front (rev g) := ⟨138-i,by omega,by simpa [rev,show 138-(138-i)=i by omega] using red⟩
    obtain ⟨x,mem,shape⟩:=cls (rev g) (local_rev loc) ((reverse_count g 139).trans sparse)
      (by simpa [rev] using left) reflected
    obtain ⟨_,_,ev,od,_,_⟩:=known x mem
    rcases side with rfl|rfl
    · exact covered g (mirror x.points) (reflected_shape shape) ev
    · exact covered g (mirror x.points) (reflected_shape shape) od

#print axioms cap_from_boundary
end Green17FrontSignatures
