module
prelude
public import UpperHalfSchur

@[expose] public section
namespace Erdos41.SchurReflectionDefect
open UpperHalfSchur

/-- Ordered representations of c by two missing input indices. -/
def holes (S : Finset Nat) (c : Nat) : Finset Nat :=
  (Finset.Ico 1 c).filter (fun x => x∉S ∧ c-x∉S)

/-- The exact correction term to the two-set reflection bound is the
representation count from the complementary occupied pattern. -/
theorem identity (S : Finset Nat) (c : Nat) (hc : c∈S)
    (extent : ∀x∈S,1≤x ∧ x≤c) :
    (fiber S c).card+(c-1)=2*(S.card-1)+(holes S c).card := by
  let F := S.erase c
  let G := F.image (fun x => c-x)
  let B := Finset.Ico 1 c
  have ownF {x : Nat} (hx : x∈F) : x∈S ∧ x∈B := by
    obtain ⟨ne,own⟩ := Finset.mem_erase.mp hx
    obtain ⟨pos,le⟩ := extent x own
    exact ⟨own,Finset.mem_Ico.mpr ⟨pos,lt_of_le_of_ne le ne⟩⟩
  have inv {x : Nat} (hx : x∈B) : c-x∈B := by
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hx
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have ftest {x : Nat} (hx : x∈B) : x∈F ↔ x∈S :=
    ⟨fun h => (ownF h).1,fun h => Finset.mem_erase.mpr ⟨(Finset.mem_Ico.mp hx).2.ne,h⟩⟩
  have gtest {x : Nat} (hx : x∈B) : x∈G ↔ c-x∈S := by
    constructor
    · intro member
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp member
      have bound := (Finset.mem_Ico.mp (ownF hy).2).2
      have back : c-x=y := by omega
      exact back.symm ▸ (ownF hy).1
    · intro member
      have lt := (Finset.mem_Ico.mp hx).2
      exact Finset.mem_image.mpr ⟨c-x,(ftest (inv hx)).mpr member,by omega⟩
  have together : F∪G⊆B := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (ownF h).2
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact inv (ownF hy).2
  have both : F∩G=fiber S c := by
    ext x
    constructor
    · intro h
      obtain ⟨f,g⟩ := Finset.mem_inter.mp h
      have inside := (ownF f).2
      exact Finset.mem_filter.mpr ⟨(ownF f).1,(Finset.mem_Ico.mp inside).2,(gtest inside).mp g⟩
    · intro h
      obtain ⟨own,lt,other⟩ := Finset.mem_filter.mp h
      have window : x∈B := Finset.mem_Ico.mpr ⟨(extent x own).1,lt⟩
      exact Finset.mem_inter.mpr ⟨(ftest window).mpr own,(gtest window).mpr other⟩
  have missing : B \ (F∪G)=holes S c := by
    ext x
    by_cases hx : x∈B
    · change (x∈B \ (F∪G)) ↔ x∈B.filter (fun y => y∉S ∧ c-y∉S)
      simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_union,hx,true_and,ftest hx,gtest hx,not_or]
    · exact ⟨fun h => False.elim (hx (Finset.mem_sdiff.mp h).1),
        fun h => False.elim (hx (Finset.mem_filter.mp h).1)⟩
  have cardG : G.card=F.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy eq
    have a := (Finset.mem_Ico.mp (ownF hx).2).2
    have b := (Finset.mem_Ico.mp (ownF hy).2).2
    omega
  have counted := Finset.card_union_add_card_inter F G
  have holeCount := Finset.card_sdiff_add_card_eq_card together
  have cardF : F.card=S.card-1 := Finset.card_erase_of_mem hc
  have cardB : B.card=c-1 := Nat.card_Ico 1 c
  rw [both] at counted
  rw [missing] at holeCount
  omega

end Erdos41.SchurReflectionDefect
#print axioms Erdos41.SchurReflectionDefect.identity
