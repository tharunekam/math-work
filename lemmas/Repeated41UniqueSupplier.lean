module
prelude
public import Repeated41ForestPartition
public import Init.Data.List.Pairwise
import Init.Data.List.Perm
import Init.Classical
import Init.RCases
import Init.Omega

public section
namespace Repeated41ForestSplit

private theorem parent_unique {children : Nat → List Nat} {P : List Nat}
    (nd : (P.flatMap children).Nodup) {p r q : Nat}
    (hp : p ∈ P) (hr : r ∈ P) (pq : q ∈ children p) (rq : q ∈ children r) : p=r := by
  induction P with
  | nil => cases hp
  | cons x xs ih =>
    change (children x ++ xs.flatMap children).Nodup at nd
    obtain ⟨_,nt,disjoint⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp hp with firstP|tailP
    · rcases List.mem_cons.mp hr with firstR|tailR
      · exact firstP.trans firstR.symm
      · have atX : q ∈ children x := firstP ▸ pq
        exact False.elim (disjoint q atX q (List.mem_flatMap.mpr ⟨r,tailR,rq⟩) rfl)
    · rcases List.mem_cons.mp hr with firstR|tailR
      · have atX : q ∈ children x := firstR ▸ rq
        exact False.elim (disjoint q atX q (List.mem_flatMap.mpr ⟨p,tailP,pq⟩) rfl)
      · exact ih nt tailP tailR

/-- Multiplicity one in the complete prime cover supplies a unique parent for
every ordinary child and excludes both exceptional roots at such a vertex. -/
theorem has_supplier {P r1 r2 : List Nat} {children : Nat → List Nat}
    (nd : P.Nodup) (cover : P.Perm ((r1++r2)++P.flatMap children)) :
    ∃ source : Nat → Supplier, (∀ q ∈ r1, source q = .binary) ∧
      (∀ q ∈ r2, source q = .repeated) ∧
      ∀ p ∈ P, ∀ q ∈ children p, source q = .ordinary p := by
  classical
  have allND := cover.nodup_iff.mp nd
  obtain ⟨rootND,childND,apart⟩ := List.nodup_append.mp allND
  have rootsApart := (List.nodup_append.mp rootND).2.2
  let par (q : Nat) := if h : ∃ p ∈ P, q ∈ children p then Classical.choose h else 0
  let src (q : Nat) := if q ∈ r1 then Supplier.binary else if q ∈ r2 then .repeated else .ordinary (par q)
  refine ⟨src,fun q h => by simp [src,h],?_,?_⟩
  · intro q hr
    have h : q ∉ r1 := fun hs => rootsApart q hs q hr rfl
    simp [src,h,hr]
  · intro p hp q hq
    have hit : ∃ x ∈ P, q ∈ children x := ⟨p,hp,hq⟩
    have outside (h : q ∈ r1++r2) : False := apart q h q (List.mem_flatMap.mpr hit) rfl
    have hs : q ∉ r1 := fun h => outside (List.mem_append_left _ h)
    have ht : q ∉ r2 := fun h => outside (List.mem_append_right _ h)
    have parent := Classical.choose_spec hit
    have eq := parent_unique childND parent.1 hp parent.2 hq
    simp [src,hs,ht,par,dif_pos hit,eq]

end Repeated41ForestSplit
