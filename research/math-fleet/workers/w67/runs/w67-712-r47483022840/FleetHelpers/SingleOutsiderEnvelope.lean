import FleetHelpers.OneOutsiderBound

namespace FleetHelpers.SingleOutsiderEnvelope
open Finset FleetHelpers.OneOutsiderBound

/-- The degree lost at the old outsider pays for every pair in a prescribed independent set. -/
theorem oldPlusPairs {n : Nat} (F : Finset (Finset (Fin (n+1)))) (z : Fin (n+1))
    (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (X : Finset (Fin (n+1))) (sub : X⊆W z)
    (avoids : ∀ T∈F,z∈T → ¬T⊆insert z X) :
    F.card+X.card.choose 2 ≤ Hypergraph.cliqueExtremalNumber n 3 4+n.choose 2 := by
  classical
  let D := W z\X
  have wc : (W z).card=n := by simp [W]
  have xc : X.card≤n := by simpa only [wc] using card_le_card sub
  have dc : D.card=n-X.card := by rw [show D=W z\X from rfl,card_sdiff_of_subset sub,wc]
  have dz : z∉D := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have cover : ∀ T∈F,z∈T → ∃ x∈T,x∈D := by
    intro T hT hz
    by_contra! miss
    apply avoids T hT hz
    intro x hx
    by_cases same : x=z
    · exact mem_insert.mpr (Or.inl same)
    · apply mem_insert.mpr
      apply Or.inr
      by_contra off
      exact miss x hx (mem_sdiff.mpr ⟨mem_erase.mpr ⟨same,mem_univ _⟩,off⟩)
  have bound := FleetHelpers.RootLinkCover.oldUpper (n-X.card) F z u safe D dz dc.le cover
  rwa [show n-(n-X.card)=X.card by omega] at bound

theorem seventeen (F A B : Finset (Finset (Fin 15))) (z : Fin 15) (u : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) (uA : A.IsUniform 2) (uB : B.IsUniform 2)
    (sep : separated z A B) (ca : triangleFreeOn F A) (cb : triangleFreeOn F B)
    (cap14 : Hypergraph.cliqueExtremalNumber 14 3 4≤220)
    (cap15 : Hypergraph.cliqueExtremalNumber 15 3 4≤275) :
    14+A.card+B.card+F.card≤403 := by
  classical
  have old := FleetHelpers.MarkedExtremalEnvelope.ordinaryBound F u safe
  have wc : (W z).card=14 := by simp [W]
  have ind : independence F z≤284-F.card := by
    unfold independence
    apply Finset.sup_le
    intro X hx
    obtain ⟨hxW,avoid⟩ := mem_filter.mp hx
    have sub := mem_powerset.mp hxW
    have xc : X.card≤14 := by rw [← wc]; exact card_le_card sub
    have pairCap := oldPlusPairs (n:=14) F z u safe X sub avoid
    have c14 : (14:Nat).choose 2=91 := by decide
    rw [c14] at pairCap
    by_cases small : X.card≤9
    · omega
    · have monotone : (10:Nat).choose 2≤X.card.choose 2 := Nat.choose_le_choose 2 (by omega)
      rw [show (10:Nat).choose 2=45 by decide] at monotone
      omega
  have total := estimate F A B z u uA uB sep ca cb
  rw [wc,show (14:Nat).choose 2=91 by decide] at total
  omega

end FleetHelpers.SingleOutsiderEnvelope
