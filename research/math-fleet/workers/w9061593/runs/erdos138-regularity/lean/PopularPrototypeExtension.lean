import DifferenceLiftLaw

namespace E138Regularity.Higher
open Finset
open scoped Pointwise
open Classical

/-- Input values realizing an oriented difference t in the source prototype. -/
noncomputable def chartDiffSources {G:Type*} [AddCommGroup G] [DecidableEq G]
    (A:Finset G) (t:G) : Finset G := A.filter (fun x=>x-t∈A)

/-- Deleting e points from the prototype destroys at most 2e representations
of any one difference. Every more popular difference therefore occurs in
the actual row, regardless of the added or deleted points in other rows. -/
theorem chart_popular_difference_survives {G:Type*} [AddCommGroup G] [DecidableEq G]
    (A S:Finset G) (t:G) (pop:2*(A\S).card<(chartDiffSources A t).card) : t∈S-S := by
  classical
  by_contra absent
  let E:=A\S
  let shifted:=E.map (Equiv.addRight t).toEmbedding
  have sub:chartDiffSources A t⊆E∪shifted := by
    intro x hx
    obtain ⟨xa,xt⟩:=Finset.mem_filter.mp hx
    by_cases xs:x∈S
    · have notin:x-t∉S := by
        intro ys
        apply absent
        have e:x-(x-t)=t := by abel
        rw [←e]
        exact Finset.sub_mem_sub xs ys
      apply Finset.mem_union_right
      apply Finset.mem_map.mpr
      exact ⟨x-t,Finset.mem_sdiff.mpr ⟨xt,notin⟩,by change x-t+t=x;abel⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨xa,xs⟩)
  have cardS:shifted.card=E.card := Finset.card_map _
  have limit: (chartDiffSources A t).card≤2*E.card := by
    calc
      _ ≤ (E∪shifted).card := Finset.card_le_card sub
      _ ≤ E.card+shifted.card := Finset.card_union_le
      _ = _ := by rw [cardS];omega
  exact (Nat.not_lt_of_ge limit) pop

/-- An order-twelve row extends to the entire common translated popular
difference set whenever the fixed anchor is present in that original row. -/
theorem extend_order_twelve_to_popular_prototype {p:ℕ} [Fact p.Prime]
    (A P S:Finset (ZMod p)) (f:ZMod p→ZMod p) (law:IsAddFreimanHom 12 (S:Set (ZMod p)) Set.univ f)
    (o:ZMod p) (ho:o∈S) (pop:∀ t∈P,2*(A\S).card<(chartDiffSources A t).card) :
    ∃ g:ZMod p→ZMod p, IsAddFreimanHom 6 (P:Set (ZMod p)) Set.univ g ∧
      ∀ x∈S,x-o∈P → f x=f o+g (x-o) := by
  classical
  obtain ⟨g,full,spec⟩:=freiman_difference_lift S f 6 (by decide) law
  have inclusion:(P:Set (ZMod p))⊆((S-S):Set (ZMod p)) :=
    fun t ht=>chart_popular_difference_survives A S t (pop t ht)
  refine ⟨g,IsAddFreimanHom.subset inclusion full (fun _ _=>Set.mem_univ _),?_⟩
  intro x hx _
  rw [spec x hx o ho]
  abel

end E138Regularity.Higher