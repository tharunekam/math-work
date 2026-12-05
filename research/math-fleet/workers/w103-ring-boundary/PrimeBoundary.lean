import BoundaryLift

/-! The F₂ × F_p multiplication-table lift, using ordinary modular arithmetic
and the prime divisibility property. -/
namespace Ramsey552.PrimeBoundary
open BoundaryLift

def PrimeProduct (p : Nat) : Prop :=
  ∀ a b : Int, (p:Int)∣a*b → (p:Int)∣a ∨ (p:Int)∣b

/-- In the binary coordinate addition is XOR and multiplication is AND. -/
def binary : Coordinate Bool Bool where
  next a b x := (a && b).xor x
  twice := by decide
  separate := by decide

def residue {p : Nat} (pos : 0<p) (z : Int) : Fin p :=
  ⟨(z%p).toNat,(Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))⟩

def next {p : Nat} (pos : 0<p) (a b x : Fin p) : Fin p :=
  residue pos ((a.val:Int)*b.val-x.val)

private theorem same {p : Nat} {x y : Fin p} (d : (p:Int)∣(x.val:Int)-y.val) : x=y := by
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)
  have hx:=x.isLt
  have hy:=y.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at eq
  exact Fin.ext (by omega)

private theorem block {p : Nat} (pos : 0<p) (a b x : Fin p) :
    (p:Int)∣(x.val:Int)+(next pos a b x).val-(a.val:Int)*b.val := by
  have val : ((next pos a b x).val:Int) = ((a.val:Int)*b.val-x.val)%p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [val]
  obtain ⟨m,hm⟩ := Int.dvd_emod_sub_self (x:=(a.val:Int)*b.val-x.val) (m:=(p:Int))
  exact ⟨m,by omega⟩

private theorem rectangle {p i j a b x y z w : Int} (xz : p∣x+z-i*a) (yz : p∣y+z-j*a)
    (xw : p∣x+w-i*b) (yw : p∣y+w-j*b) : p∣(i-j)*(a-b) := by
  obtain ⟨m,hm⟩ := xz
  obtain ⟨n,hn⟩ := yz
  obtain ⟨v,hv⟩ := xw
  obtain ⟨s,hs⟩ := yw
  refine ⟨-m+n+v-s,?_⟩
  calc
    (i-j)*(a-b) = -(x+z-i*a)+(y+z-j*a)+(x+w-i*b)-(y+w-j*b) := by grind
    _ = _ := by rw [hm,hn,hv,hs];grind

def primeCoordinate {p : Nat} (pos : 0<p) (prime : PrimeProduct p) : Coordinate (Fin p) (Fin p) where
  next := next pos
  twice a b x := by
    have first:=block pos a b x
    have second:=block pos b a (next pos a b x)
    rw [Int.mul_comm (b.val:Int) (a.val:Int)] at second
    obtain ⟨m,hm⟩ := first
    obtain ⟨n,hn⟩ := second
    apply same
    exact ⟨n-m,by rw [Int.mul_sub];omega⟩
  separate a b c d x y ab cd eq ne := by
    have ac:=block pos a c x
    have bc:=block pos b c y
    have ad:=block pos a d x
    have bd:=block pos b d y
    rw [←eq] at bc
    rw [←ne] at bd
    rcases prime _ _ (rectangle ac bc ad bd) with left|right
    · exact ab (same left)
    · exact cd (same right)

def advance {p : Nat} (pos : 0<p) (i : Fin p) : Fin p :=
  ⟨if i.val+1<p then i.val+1 else 0,by split <;> omega⟩

def retreat {p : Nat} (pos : 0<p) (i : Fin p) : Fin p :=
  ⟨if i.val=0 then p-1 else i.val-1,by have:=i.isLt;split <;> omega⟩

private theorem forward_back {p : Nat} (pos : 0<p) (i : Fin p) : advance pos (retreat pos i)=i := by
  apply Fin.ext
  have:=i.isLt
  dsimp only [advance,retreat];split <;> split <;> omega

private theorem back_forward {p : Nat} (pos : 0<p) (i : Fin p) : retreat pos (advance pos i)=i := by
  apply Fin.ext
  have:=i.isLt
  dsimp only [advance,retreat];split <;> split <;> omega

private theorem free {p : Nat} (big : 1<p) (i : Fin p) : advance (by omega) i≠i := by
  intro eq
  have:=congrArg Fin.val eq
  have hi:=i.isLt
  dsimp only [advance] at this
  split at this <;> omega

/-- Two full parity layers and two coordinates in each fiber, giving
(2p)² vertices. -/
abbrev Vertex (p : Nat) := BoundaryLift.Vertex (Fin p) Bool (Fin p)

def Adj {p : Nat} (big : 1<p) (prime : PrimeProduct p) : Vertex p→Vertex p→Prop :=
  BoundaryLift.Adj binary (primeCoordinate (by omega) prime) (advance (by omega))

theorem symmetric {p : Nat} (big : 1<p) (prime : PrimeProduct p) {x y : Vertex p}
    (h : Adj big prime x y) : Adj big prime y x := BoundaryLift.symmetric _ _ _ h

theorem loopless {p : Nat} (big : 1<p) (prime : PrimeProduct p) (x : Vertex p) : ¬Adj big prime x x :=
  BoundaryLift.loopless _ _ _ x

theorem common_unique {p : Nat} (big : 1<p) (prime : PrimeProduct p)
    {x y z w : Vertex p} (xy : x≠y) (xz : Adj big prime x z) (yz : Adj big prime y z)
    (xw : Adj big prime x w) (yw : Adj big prime y w) : z=w := by
  apply BoundaryLift.common_unique _ _ _ _ xy xz yz xw yw
  intro i j eq
  exact ((back_forward (by omega) i).symm.trans (congrArg (retreat (by omega : 0<p)) eq)).trans (back_forward _ j)

theorem slots {p : Nat} (big : 1<p) (prime : PrimeProduct p) (x : Vertex p) :
    ∃ code : Sum {j : Fin p // j≠x.1.2} Bool→Vertex p,
      (∀ a b, code a=code b→a=b) ∧ ∀ y,Adj big prime x y ↔ ∃ a,code a=y :=
  BoundaryLift.slots binary (primeCoordinate (by omega) prime) (advance (by omega)) (retreat (by omega))
    (forward_back _) (back_forward _) (free big) x

#print axioms symmetric
#print axioms loopless
#print axioms common_unique
#print axioms slots
end Ramsey552.PrimeBoundary
