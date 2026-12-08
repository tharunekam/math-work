import ActualFrontier
import RectangularSector

namespace PentominoPhysical
open PentominoRectangularSector (cell anchor arm)
open PentominoSector18.Geometry (OnV mem_official)

/-- Reflect the longitudinal coordinate. The second coordinate is the inward
strip depth and remains unchanged. -/
def flipSlot {n : Nat} (q : Slot n) : Slot n :=
  (⟨n-3-q.1.val,by have h := q.1.isLt; omega⟩,q.2.1,
    ⟨1-q.2.2.1.val,by omega⟩,q.2.2.2)

theorem flipSlot_twice {n : Nat} (q : Slot n) : flipSlot (flipSlot q)=q := by
  rcases q with ⟨⟨i,hi⟩,j,⟨a,ha⟩,b⟩
  simp [flipSlot,Prod.mk.injEq,Fin.ext_iff] <;> omega

def flipPoint (n : Nat) (p : Nat × Nat) := (n-1-p.1,p.2)

theorem flipPoint_twice {n : Nat} {p : Nat × Nat} (hx : p.1<n) :
    flipPoint n (flipPoint n p)=p := by
  rcases p with ⟨x,y⟩
  ext <;> simp [flipPoint] <;> omega

theorem footprint_in_board {n : Nat} {q : Slot n} {p : Nat × Nat} (hp : p∈footprint q) :
    p.1<n ∧ p.2<n := by
  have r := (row_bounds hp).2
  have c := (column_bounds hp).2
  have ri := q.1.isLt
  have ci := q.2.1.isLt
  omega

theorem flip_membership {n : Nat} (q : Slot n) (p : Nat × Nat)
    (x : p.1<n) (y : p.2<n) :
    p∈footprint q ↔ flipPoint n p∈footprint (flipSlot q) := by
  rcases q with ⟨⟨i,hi⟩,⟨j,hj⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rcases p with ⟨u,v⟩
  exact PentominoRectangularSector.reflected (n:=n) (i:=i) (j:=j) (a:=a) (b:=b)
    (x:=u) (y:=v) (by omega) (by omega) (by omega) (by omega) x y true false

def reflectedActive {n : Nat} (active : Slot n → Prop) (q : Slot n) := active (flipSlot q)

theorem reflected_unique {n : Nat} {active : Slot n → Prop}
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r) :
    ∀ p q r, reflectedActive active q → reflectedActive active r →
      p∈footprint q → p∈footprint r → q=r := by
  intro p q r hq hr pq pr
  have bd := footprint_in_board pq
  have eq := unique (flipPoint n p) (flipSlot q) (flipSlot r) hq hr
    ((flip_membership q p bd.1 bd.2).mp pq) ((flip_membership r p bd.1 bd.2).mp pr)
  simpa only [flipSlot_twice] using congrArg flipSlot eq

/-- On the two seam rows the two sweeps divide the very same original
packing at complementary anchor indices. -/
theorem reflected_earlier {n d split far : Nat} (active : Slot n → Prop)
    (width : n=split+far+2) (p : Nat × Nat) (x : p.1<n) (y : p.2<n) :
    earlier (reflectedActive active) d far (flipPoint n p) ↔
      ∃ q, active q ∧ split≤q.1.val ∧ q.2.1.val<d ∧ p∈footprint q := by
  constructor
  · rintro ⟨q,hq,hi,hj,hp⟩
    have qi := q.1.isLt
    refine ⟨flipSlot q,hq,?_,hj,?_⟩
    · change split≤n-3-q.1.val
      omega
    · apply (flip_membership (flipSlot q) p x y).mpr
      simpa only [flipSlot_twice] using hp
  · rintro ⟨q,hq,hi,hj,hp⟩
    refine ⟨flipSlot q,?_,?_,hj,(flip_membership q p x y).mp hp⟩
    · simpa only [reflectedActive,flipSlot_twice] using hq
    · change n-3-q.1.val<far
      have qi := q.1.isLt
      omega

end PentominoPhysical
#print axioms PentominoPhysical.flip_membership
#print axioms PentominoPhysical.reflected_unique
#print axioms PentominoPhysical.reflected_earlier
