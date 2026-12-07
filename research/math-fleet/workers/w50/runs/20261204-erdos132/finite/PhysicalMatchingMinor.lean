import PhysicalCensusSchema
import MarkedSeedCore
import Init.Data.List.Perm
import Init.Data.List.Nat.Pairwise

namespace Erdos132.PhysicalMatchingMinor
open Erdos132.PhysicalCensusLaws Erdos132.PhysicalMinorCertificate Erdos132.MarkedSeedTemplates

private def At (E : V→V→Bool) (a b : V) := ∀z,E a z=true ↔ z=b

set_option maxHeartbeats 600000 in
private theorem single (E : V→V→Bool) (C : Laws E)
    (noPath : ¬PathSeed (fun a b => E a b=true)) (a b c d e f : V)
    (unique : [a,b,c,d,e,f].Nodup) (ab : E a b=true) (cd : E c d=true) (ef : E e f=true) : At E a b := by
  intro z
  constructor
  · intro az
    apply Classical.byContradiction
    intro zb
    have za : z≠a := by
      rintro rfl
      rw [C.ir] at az
      contradiction
    have ba : E b a=true := (C.sym b a).trans ab
    have clean := unique
    simp at clean
    by_cases hit : z=c ∨ z=d
    · rcases hit with rfl|rfl
      · exact noPath ⟨b,a,c,e,f,by simp_all [ne_comm] <;> grind,ba,az,ef⟩
      · exact noPath ⟨b,a,d,e,f,by simp_all [ne_comm] <;> grind,ba,az,ef⟩
    · have zc : z≠c := fun h => hit (Or.inl h)
      have zd : z≠d := fun h => hit (Or.inr h)
      exact noPath ⟨b,a,z,c,d,by simp_all [ne_comm] <;> grind,ba,az,cd⟩
  · rintro rfl
    exact ab

private def negativeIdentity (i j : Nat) : Int := if i=j then -1 else 0

theorem negative_identity_determinant :
    det5 (fun i j => if i=j then (-1:Int) else 0) = -1 := by decide +kernel

private theorem determinant : det5 negativeIdentity%3=2 := by
  rw [show det5 negativeIdentity=(-1:Int) from negative_identity_determinant] <;> decide

private theorem misses {E : V→V→Bool} {a b c : V} (only : At E a b) (diff : c≠b) : E a c=false := by
  cases h : E a c with
  | false => rfl
  | true => exact (diff ((only c).mp h)).elim

set_option maxHeartbeats 1800000 in
/-- A path-free matching of three edges already contradicts one signed physical minor.
Any seventh site gives a Gram origin with six zero spokes to the matched endpoints. -/
theorem impossible (E : V→V→Bool) (C : Laws E)
    (noPath : ¬PathSeed (fun a b => E a b=true)) (matching : MatchingSeed (fun a b => E a b=true)) : False := by
  classical
  obtain ⟨a,b,c,d,e,f,unique,ab,cd,ef⟩ := matching
  have clean := unique
  simp at clean
  have aa := single E C noPath a b c d e f unique ab cd ef
  have bb := single E C noPath b a c d e f (by simp_all [ne_comm] <;> grind) ((C.sym b a).trans ab) cd ef
  have cc := single E C noPath c d a b e f (by simp_all [ne_comm] <;> grind) cd ab ef
  have dd := single E C noPath d c a b e f (by simp_all [ne_comm] <;> grind) ((C.sym d c).trans cd) ab ef
  have ee := single E C noPath e f a b c d (by simp_all [ne_comm] <;> grind) ef ab cd
  have ff := single E C noPath f e a b c d (by simp_all [ne_comm] <;> grind) ((C.sym f e).trans ef) ab cd
  have seventh : ∃o : V,o∉[a,b,c,d,e,f] := Classical.byContradiction fun absent => by
    have sub : List.finRange 10 ⊆ [a,b,c,d,e,f] := by
      intro w _
      exact Classical.byContradiction (fun h => absent ⟨w,h⟩)
    have bound := (List.nodup_finRange 10).length_le_of_subset sub
    simp at bound <;> omega
  obtain ⟨o,away⟩ := seventh
  let row (i : Fin 5) : V := [a,b,c,d,e][i.val]!
  let col (i : Fin 5) : V := [b,a,d,c,f][i.val]!
  have pair (i : Fin 5) : At E (row i) (col i) ∧ At E (col i) (row i) ∧ o≠row i ∧ o≠col i := by
    have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
    rcases cases with hi|hi|hi|hi|hi <;> simp [row,col,hi] <;> simp_all [ne_comm] <;> grind
  have columns : [b,a,d,c,f].Nodup := by simp_all [ne_comm] <;> grind
  have one : Function.Injective col := by
    intro i j h
    apply Fin.ext
    have ib : i.val<[b,a,d,c,f].length := by simpa using i.isLt
    have jb : j.val<[b,a,d,c,f].length := by simpa using j.isLt
    exact (List.getElem!_inj ib jb columns).mp h
  have result := C.minor_zero o row col negativeIdentity (by
    intro i j
    have ri := misses (pair i).1 (pair i).2.2.2
    have cj := misses (pair j).2.1 (pair j).2.2.1
    by_cases same : i=j
    · subst j
      have hit : E (row i) (col i)=true := ((pair i).1 _).mpr rfl
      simp [negativeIdentity,bitInt,ri,cj,hit]
    · have diff : col j≠col i := fun h => same (one h).symm
      have missing := misses (pair i).1 diff
      have vals : i.val≠j.val := fun h => same (Fin.ext h)
      simp [negativeIdentity,bitInt,vals,ri,cj,missing])
  have clash := determinant
  omega

/-- With at most one marked neighbour at each vertex, three disjoint marked
edges are already excluded by the same fixed minor. -/
theorem no_three_disjoint (E : V→V→Bool) (C : Laws E)
    (one : ∀a b c,E a b=true→E a c=true→b=c) :
    ¬MatchingSeed (fun a b => E a b=true) := by
  intro matching
  refine impossible E C ?_ matching
  rintro ⟨a,b,c,d,e,unique,ab,bc,_⟩
  have ac := one b a c ((C.sym b a).trans ab) bc
  subst c
  simp at unique

end Erdos132.PhysicalMatchingMinor
#print axioms Erdos132.PhysicalMatchingMinor.negative_identity_determinant
#print axioms Erdos132.PhysicalMatchingMinor.impossible
#print axioms Erdos132.PhysicalMatchingMinor.no_three_disjoint
