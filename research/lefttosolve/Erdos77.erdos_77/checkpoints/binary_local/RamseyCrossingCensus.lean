prelude
import RamseyCrossingLoss
import RamseySlicedCensus
import RamseyAdjacentCount

namespace Erdos77Blocks

open Erdos77Binary (Cube total total_mono total_one)
open Erdos77BinarySwitch (sum_scale sum_add)
open Erdos77CycleGap (bit)
open Erdos77Harris (truth holds population)
open Erdos77Anchor (sum_exchange sum_at_le)
open Erdos77Face (fixedCell fixedCell_of fiber_population has_face)
open Erdos77ExtensionRows (Table Mask size size_congr Monochrome Has Avoid extend wordRow ofRow entries_ofRow
  admissible avoid_old_of_extend)

/-- An ordinary old-vertex monochromatic clique meeting both old blocks. -/
noncomputable def crossClique (n k : Nat) (g : Table) (a : Mask) (c : Bool) (u : Cube n) :=
  let s:=wordRow n u
  truth (size n s=k ∧ Monochrome n g c s ∧
    (∃i,i<n ∧ s i=true ∧ a i=true) ∧ (∃j,j<n ∧ s j=true ∧ a j=false))

private theorem cell_mass (n : Nat) (s : Mask) (c : Bool) :
    population n (fixedCell n s c)=(2:Int)^(n-size n s) := by
  obtain ⟨d,⟨face⟩,eq⟩:=has_face n s
  have h:=fiber_population c face (fun _ => true)
  have dim:n-size n s=d:=by omega
  rw [dim]
  have one : population d (fun _ => true)=(2:Int)^d := total_one d
  simpa only [Bool.and_true,one] using h

private theorem covered_density (n : Nat) (F R : Cube n → Bool) (c : Bool) (k : Nat)
    (sz : ∀u,R u=true → size n (wordRow n u)=k)
    (cover : ∀x,F x=true → ∃u,R u=true ∧ fixedCell n (wordRow n u) c x=true) :
    population n F≤(2:Int)^(n-k)*population n R := by
  let f (u x : Cube n):=bit (R u)*bit (fixedCell n (wordRow n u) c x)
  have pos (z : Bool) : 0≤bit z := by cases z <;> decide
  have nz (u x : Cube n) : 0≤f u x := Int.mul_nonneg (pos _) (pos _)
  have each (x : Cube n) : bit (F x)≤total n (fun u => f u x) := by
    cases e : F x with
    | false =>
      have bound:=total_mono n (fun u => nz u x)
      have q:=sum_scale n 0 (fun _ => 1)
      have z:total n (fun _ => (0:Int))=0 := by simpa using q
      change 0≤total n (fun u => f u x)
      simpa only [z] using bound
    | true =>
      obtain ⟨u,ru,cx⟩:=cover x e
      have h:=sum_at_le n (fun u => f u x) (fun u => nz u x) u
      have one:f u x=1 := by simp [f,ru,cx,bit]
      rw [one] at h
      exact h
  have label (u : Cube n) : total n (f u)=(2:Int)^(n-k)*bit (R u) := by
    change total n (fun x => bit (R u)*bit (fixedCell n (wordRow n u) c x))=_
    rw [sum_scale]
    change bit (R u)*population n (fixedCell n (wordRow n u) c)=_
    cases ru : R u with
    | false => simp [bit]
    | true => simp [bit,cell_mass,sz u ru]
  have h:=total_mono n each
  rw [sum_exchange n n (fun x u => f u x),funext label,sum_scale] at h
  exact h

private theorem crossing_witness (n k : Nat) (g : Table) (a : Mask) (c : Bool) (x : Cube n)
    (old : ¬Has n g c (k+1)) (cross : Crossing n g a c (k+1) (wordRow n x)) :
    ∃u,crossClique n k g a c u=true ∧ fixedCell n (wordRow n u) c x=true := by
  obtain ⟨s,sz,mono,red,blue⟩:=cross
  have orig : Monochrome n g c s := by
    intro i hi j hj si sj
    simpa [extend,Nat.ne_of_lt hi] using mono i (by omega) j hj si sj
  have top:s n=true := by
    cases z : s n with
    | true => rfl
    | false => exact (old ⟨s,by simpa [size,z] using sz,orig⟩).elim
  have card:size n s=k := by simpa [size,top] using sz
  let u:=ofRow n s
  have eq (i : Nat) (hi : i<n) : wordRow n u i=s i := entries_ofRow n s i hi
  refine ⟨u,(holds _).mpr ⟨(size_congr eq).trans card,?_,?_,?_⟩,?_⟩
  · intro i hi j hj si sj
    exact orig i hi j hj (eq i hi ▸ si) (eq j (by omega) ▸ sj)
  · obtain ⟨i,hi,si,ai⟩:=red
    exact ⟨i,hi,(eq i hi).trans si,ai⟩
  · obtain ⟨i,hi,si,ai⟩:=blue
    exact ⟨i,hi,(eq i hi).trans si,ai⟩
  · apply fixedCell_of
    intro i hi ui
    have h:=mono n (by omega) i hi top (eq i hi ▸ ui)
    simpa [extend] using h

/-- Each old crossing clique of order k forbids at most a 2^(-k)
fraction of all attachment words, with arbitrary overlap of cliques. -/
theorem crossing_density (n k : Nat) (g : Table) (a : Mask) (c : Bool) (old : ¬Has n g c (k+1)) :
    population n (fun x => truth (Crossing n g a c (k+1) (wordRow n x)))≤
      (2:Int)^(n-k)*population n (crossClique n k g a c) := by
  exact covered_density n _ _ c k (fun u ru => ((holds _).mp ru).1)
    (fun x hx => crossing_witness n k g a c x old ((holds _).mp hx))

/-- The entire error in the smaller-parameter product is bounded by the
number of actual old crossing (k-1)- and (l-1)-cliques times the exact
sizes of their forbidden attachment cylinders. -/
theorem crossing_spill_bound (n r b : Nat) (g : Table) (a : Mask)
    (anchor : Avoid (n+1) (extend g n a) (r+2) (b+2)) :
    population n (spill n r b g a)≤
      (2:Int)^(n-(r+1))*population n (crossClique n (r+1) g a true)+
      (2:Int)^(n-(b+1))*population n (crossClique n (b+1) g a false) := by
  let R (x : Cube n):=truth (Crossing n g a true (r+2) (wordRow n x))
  let B (x : Cube n):=truth (Crossing n g a false (b+2) (wordRow n x))
  have each (x : Cube n) : bit (spill n r b g a x)≤bit (R x)+bit (B x) := by
    have one (t : Bool) : bit t≤1 := by cases t <;> decide
    by_cases hr : Crossing n g a true (r+2) (wordRow n x) <;>
      by_cases hb : Crossing n g a false (b+2) (wordRow n x)
    · simpa [R,B,truth,hr,hb,bit] using (Int.le_trans (one _) (by decide : (1:Int)≤2))
    · simpa [R,B,truth,hr,hb,bit] using one (spill n r b g a x)
    · simpa [R,B,truth,hr,hb,bit] using one (spill n r b g a x)
    · simp [R,B,spill,truth,hr,hb,bit]
  have h:=total_mono n each
  rw [sum_add] at h
  have old:=avoid_old_of_extend n _ _ g a anchor
  exact Int.le_trans h (Int.add_le_add (crossing_density n (r+1) g a true old.1)
    (crossing_density n (b+1) g a false old.2))

end Erdos77Blocks

#print axioms Erdos77Blocks.crossing_density
#print axioms Erdos77Blocks.crossing_spill_bound
