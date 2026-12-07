import FourDifferenceAffine

namespace E138Regularity.Higher
open Finset
open scoped BigOperators
open Classical

noncomputable def fiberDifferences {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) : Finset G := by
  classical exact univ.filter (fun d => ∃ a∈S, ∃ b∈S, d=a-b)

/-- Missing even one quadruple difference forces the difference set and its
translate to occupy disjoint portions of the ambient cyclic group. -/
theorem twice_difference_size_le {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (t:G) (missing : ∀ q:FiberQuad (S:Set G), q.input≠t) :
    2*(fiberDifferences S).card ≤ Fintype.card G := by
  classical
  let D := fiberDifferences S
  let E := D.map (Equiv.addLeft t).toEmbedding
  have disj : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro x hx he
    obtain ⟨y,hy,hxy⟩ := Finset.mem_map.mp he
    change t+y=x at hxy
    obtain ⟨a,ha,b,hb,hab⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨c,hc,d,hd,hcd⟩ := (Finset.mem_filter.mp hy).2
    let q : FiberQuad (S:Set G) := ⟨⟨a,ha⟩,⟨d,hd⟩,⟨b,hb⟩,⟨c,hc⟩⟩
    apply missing q
    calc
      q.input=(a-b)-(c-d) := by dsimp [q,FiberQuad.input]; abel
      _ = x-y := by rw [←hab,←hcd]
      _ = t := by rw [←hxy]; abel
  have cap := Finset.card_le_univ (D∪E)
  rw [Finset.card_union_of_disjoint disj] at cap
  have equal : E.card=D.card := Finset.card_map _
  rw [equal] at cap
  simpa only [two_mul,D] using cap

end E138Regularity.Higher
