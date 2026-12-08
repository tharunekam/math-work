import DisjointNormalizedPhysicalWords
import TerminalInheritedGridRectification

namespace E138Regularity.Straightening
open Finset

/-- The terminal Dirichlet stride may have either sign, in contrast to
the nonnegative selected ancestor strides. Its normalized integer lift
therefore takes one of three values. -/
def SignedTerminalWord (levels : List PositivePhysicalLevel) (v p low high : ℤ)
    (word : ℤ × List ℤ) : Prop :=
  -1≤word.1 ∧ word.1≤1 ∧ 0≤v-word.1*p ∧ v-word.1*p<p ∧
    word.2∈physicalLiftCandidates levels.length ∧ NormalizedPhysicalWord levels (v-word.1*p) low high word.2

private theorem normalized_terminal_rem {v n p : ℤ} (lo : 0≤v-n*p) (hi : v-n*p<p) : v%p=v-n*p := by
  calc
    _ = ((v-n*p)+n*p)%p := congrArg (fun s : ℤ => s%p) (by ring)
    _ = (v-n*p)%p := Int.add_mul_emod_self_right _ _ _
    _ = _ := Int.emod_eq_of_lt lo hi

/-- The three signed terminal lifts, combined with all finite positive
ancestor words, give a disjoint exhaustive pullback of the true nested
cyclic window, on every short Dirichlet block. -/
theorem unique_signed_terminal_word_iff (levels : List PositivePhysicalLevel) (p x d Q j lo hi : ℤ)
    (positive : 0<p) (root : 0≤x ∧ x<p) (time : 0≤j ∧ j≤Q) (short : |d|*(Q+1)≤p) :
    (∃! w, SignedTerminalWord levels (x+j*d) p lo hi w) ↔
      PhysicalLevelsSupported levels ((x+j*d)%p) ∧ lo≤originalFinalValue levels ((x+j*d)%p) ∧
      originalFinalValue levels ((x+j*d)%p)≤hi := by
  let v := x+j*d
  have z0 : 0≤v%p := Int.emod_nonneg _ positive.ne'
  have zp : v%p<p := Int.emod_lt_of_pos _ positive
  have all : ∃! n : ℤ, -1≤n ∧ n≤1 ∧ 0≤v-n*p ∧ v-n*p≤p-1 :=
    (inherited_unique_lift (lo:=0) (hi:=p-1) positive le_rfl (by omega) root time short).mp ⟨z0,by omega⟩
  constructor
  · rintro ⟨⟨n,ns⟩,⟨_,_,low,high,_,cell⟩,_⟩
    have equal : v%p=v-n*p := normalized_terminal_rem low high
    change PhysicalLevelsSupported levels (v%p) ∧ lo≤originalFinalValue levels (v%p) ∧
      originalFinalValue levels (v%p)≤hi
    rw [equal]
    exact ((normalized_physical_word_exact _ _ _ _ _).mp cell).2
  · intro retained
    obtain ⟨n,⟨nl,nh,yl,yh⟩,onlyN⟩ := all
    have cut : v-n*p<p := by omega
    have equal : v%p=v-n*p := normalized_terminal_rem yl cut
    obtain ⟨ns,⟨mem,cell⟩,onlyS⟩ := (unique_normalized_candidate_iff levels (v%p) lo hi).mpr retained
    refine ⟨(n,ns),⟨nl,nh,yl,cut,mem,equal ▸ cell⟩,?_⟩
    rintro ⟨m,ms⟩ ⟨ml,mh,low,high,member,next⟩
    have mEq := onlyN m ⟨ml,mh,low,by omega⟩
    subst m
    apply Prod.ext rfl
    apply onlyS ms
    exact ⟨member,equal.symm ▸ next⟩

end E138Regularity.Straightening
