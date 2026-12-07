module

prelude
public import CoreDivisorAvoidance
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

abbrev HasPacking (n k : Nat) := ∃ b, CandidateConclusion k b n
abbrev StrictGap (n m : Nat) := Avoids m n ∧ ¬HasPacking n (m+1)

theorem packing_down {k j b n : Nat} (le : j≤k) (p : CandidateConclusion k b n) :
    CandidateConclusion j b n := by
  obtain ⟨w,entries,pairs⟩ := p
  let cast (i : Fin j) : Fin k := ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩
  exact ⟨fun i => w (cast i),fun i => entries (cast i),fun i h lt => pairs (cast i) (cast h) lt⟩

theorem avoids_down {j m n : Nat} (le : j≤m) (avoid : Avoids m n) : Avoids j n := by
  intro d large
  let pad (i : Fin m) := if h : i.val<j then d ⟨i.val,h⟩ else 2
  have big (i : Fin m) : 1<pad i := by
    rcases Classical.em (i.val<j) with h|h
    · simpa only [pad,dif_pos h] using large ⟨i.val,h⟩
    · simpa only [pad,dif_neg h] using (by decide : 1<2)
  obtain ⟨x,allowed,pos,odd,miss⟩ := avoid pad big
  refine ⟨x,allowed,pos,odd,?_⟩
  intro i
  let v : Fin m := ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩
  have small : v.val<j := i.isLt
  simpa only [pad,dif_pos small] using miss v

theorem no_gap_of_equal_witnesses {n k b : Nat} (primal : CandidateConclusion k b n)
    (dual : ¬Avoids k n) (m : Nat) : ¬StrictGap n m := by
  rintro ⟨free,unpacked⟩
  rcases Classical.em (m<k) with low|high
  · exact unpacked ⟨b,packing_down (show m+1≤k by omega) primal⟩
  · exact dual (avoids_down (by omega) free)

#print axioms no_gap_of_equal_witnesses
end A154258.ResidueCertificate.Core
