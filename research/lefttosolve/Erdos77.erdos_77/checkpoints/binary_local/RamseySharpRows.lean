prelude
import RamseyCriticalRows

namespace Erdos77ExtensionRows

/-- Enumerate cliques inside an allowed set by omitting the greatest vertex
or adjoining it and restricting all remaining vertices to its color. -/
private def search (g : Table) (c : Bool) : Nat → Nat → Mask → Bool
  | _,0,_ => true
  | 0,_+1,_ => false
  | n+1,k+1,u => search g c n (k+1) u || (u n && search g c n k (fun i => u i && decide (g n i=c)))

private theorem search_of_witness (n : Nat) (g : Table) (c : Bool) (k : Nat) (u s : Mask)
    (sz : size n s=k) (mono : Monochrome n g c s) (sub : ∀i,i<n → s i=true → u i=true) :
    search g c n k u=true := by
  induction n generalizing k u with
  | zero =>
    have z : k=0 := sz.symm
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have old : Monochrome n g c s := fun i hi j hj si sj => mono i (by omega) j hj si sj
      have within : ∀i,i<n → s i=true → u i=true := fun i hi si => sub i (by omega) si
      cases sn : s n with
      | false =>
        have count : size n s=k+1 := by simpa [size,sn] using sz
        have hit:=ih (k+1) u count old within
        simp [search,hit]
      | true =>
        have count : size n s=k := by simp [size,sn] at sz; omega
        have ok:=sub n (by omega) sn
        have small : ∀i,i<n → s i=true → (u i && decide (g n i=c))=true := by
          intro i hi si
          simp [within i hi si,mono n (by omega) i hi sn si]
        have hit:=ih k _ count old small
        simp [search,ok,hit]

private theorem free_of_check (n : Nat) (g : Table) (c : Bool) (k : Nat)
    (ok : search g c n k (fun _ => true)=false) : ¬Has n g c k := by
  rintro ⟨s,sz,mono⟩
  have h:=search_of_witness n g c k (fun _ => true) s sz mono (fun _ _ _ => rfl)
  rw [ok] at h
  contradiction

/-- The seven-vertex base graph and its two red-neighbor assignments use
the least significant bit for vertex zero and bit i(i−1)/2+j for j<i. -/
def sharpBase (i j : Nat) : Bool := (924808:Nat).testBit (i*(i-1)/2+j)
def sharpA (i : Nat) : Bool := (14:Nat).testBit i
def sharpB (i : Nat) : Bool := (21:Nat).testBit i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- Both eight-vertex extensions avoid the forbidden cliques and their
seven-coordinate rows disagree in exactly four locations. -/
theorem sharp_three_four :
    Avoid 8 (extend sharpBase 7 sharpA) 3 4 ∧ Avoid 8 (extend sharpBase 7 sharpB) 3 4 ∧
      size 7 (fun i => sharpA i ^^ sharpB i)=4 := by
  exact ⟨⟨free_of_check _ _ _ _ (by decide),free_of_check _ _ _ _ (by decide)⟩,
    ⟨free_of_check _ _ _ _ (by decide),free_of_check _ _ _ _ (by decide)⟩,by decide⟩

end Erdos77ExtensionRows

#print axioms Erdos77ExtensionRows.sharp_three_four
