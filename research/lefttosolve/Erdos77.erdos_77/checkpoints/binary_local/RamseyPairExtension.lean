import ExtensionPatterns

namespace Erdos77Extension

variable {V : Type*}

/-- A forbidden clique in the two-apex extension with a red joining edge
contains both new vertices. The remaining old clique lies in both red neighborhoods. -/
theorem joined_pair_witness [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} {r : ℕ}
    (hA : (extension G A).CliqueFree (r+2)) (hB : (extension G B).CliqueFree (r+2))
    (bad : ¬(extension (extension G A) B.insertNone).CliqueFree (r+2)) :
    ∃ S : Finset V, G.IsNClique r S ∧ S ⊆ A ∩ B := by
  classical
  obtain ⟨t,ht⟩:=not_forall.mp bad
  obtain ⟨s,hs,hsB,_⟩:=(extension_isNClique_iff hA B.insertNone t).mp (Classical.not_not.mp ht)
  have sb : s.eraseNone ⊆ B := fun v hv => Finset.some_mem_insertNone.mp (hsB (Finset.mem_eraseNone.mp hv))
  have hn : none ∈ s := by
    by_contra h
    have old:=isNClique_eraseNone_of_not_mem G A hs h
    exact hB s.eraseNone.insertNone ((extension_isNClique_insertNone_iff G B s.eraseNone (r+1)).mpr ⟨old,sb⟩)
  have recover : s.eraseNone.insertNone=s := by
    rw [Finset.insertNone_eraseNone,Finset.insert_eq_of_mem hn]
  have w:=(extension_isNClique_insertNone_iff G A s.eraseNone r).mp (recover.symm ▸ hs)
  exact ⟨s.eraseNone,w.1,fun x hx => Finset.mem_inter.mpr ⟨w.2 hx,sb hx⟩⟩

private theorem unjoined_pair_free {G : SimpleGraph V} {A B : Finset V} {r : ℕ}
    (hA : (extension G A).CliqueFree (r+1)) (hB : (extension G B).CliqueFree (r+1))
    (U : Finset (Option V)) (hn : none ∉ U) (old : ∀v : V, some v ∈ U → v ∈ B) :
    (extension (extension G A) U).CliqueFree (r+1) := by
  classical
  apply (extension_cliqueFree_iff hA U).mpr
  intro s hs h
  have hn' : none ∉ s := fun hm => hn (hs hm)
  have sub : s.eraseNone ⊆ B := fun x hx => old x (hs (Finset.mem_eraseNone.mp hx))
  exact hB s.eraseNone.insertNone ((extension_isNClique_insertNone_iff G B s.eraseNone r).mpr
    ⟨isNClique_eraseNone_of_not_mem G A h hn',sub⟩)

variable [Fintype V] [DecidableEq V]

private theorem red_witness_of_no_two_extensions (G : SimpleGraph V) (A B : Finset V) (r b : ℕ)
    (ar : (extension G A).CliqueFree (r+2)) (ab : (extension G A)ᶜ.CliqueFree (b+2))
    (br : (extension G B).CliqueFree (r+2)) (bb : (extension G B)ᶜ.CliqueFree (b+2))
    (no : ∀ H : SimpleGraph (Option (Option V)), ¬ (H.CliqueFree (r+2) ∧ Hᶜ.CliqueFree (b+2))) :
    ∃ S : Finset V, G.IsNClique r S ∧ S ⊆ A ∩ B := by
  apply joined_pair_witness ar br
  intro hr
  apply no (extension (extension G A) B.insertNone)
  refine ⟨hr,?_⟩
  rw [compl_extension,compl_extension]
  rw [compl_extension] at ab bb
  exact unjoined_pair_free ab bb _ (by simp) (fun v h => by simpa using h)

/-- Two independently admissible one-vertex extensions of the same old graph
must have a common red r-clique and a common blue b-clique in their respective
neighbor sets whenever the two-new-vertex order reaches R(r+2,b+2). -/
theorem ramsey_pair_common_cliques (G : SimpleGraph V) (A B : Finset V) (r b : ℕ)
    (bound : SimpleGraph.classicalRamsey (r+2) (b+2) ≤ Fintype.card V+2)
    (ar : (extension G A).CliqueFree (r+2)) (ab : (extension G A)ᶜ.CliqueFree (b+2))
    (br : (extension G B).CliqueFree (r+2)) (bb : (extension G B)ᶜ.CliqueFree (b+2)) :
    (∃ S : Finset V, G.IsNClique r S ∧ S ⊆ A ∩ B) ∧
    (∃ T : Finset V, Gᶜ.IsNClique b T ∧ T ⊆ Aᶜ ∩ Bᶜ) := by
  classical
  have no (H : SimpleGraph (Option (Option V))) : ¬ (H.CliqueFree (r+2) ∧ Hᶜ.CliqueFree (b+2)) := by
    have card : SimpleGraph.classicalRamsey (r+2) (b+2) ≤ Fintype.card (Option (Option V)) := by simpa using bound
    rcases Erdos77Bounds.classicalRamsey_property_of_card _ _ card H with h|h
    · exact fun f => h.not_cliqueFree f.1
    · exact fun f => h.not_cliqueFree f.2
  refine ⟨red_witness_of_no_two_extensions G A B r b ar ab br bb no,?_⟩
  apply red_witness_of_no_two_extensions Gᶜ Aᶜ Bᶜ b r
  · simpa only [←compl_extension] using ab
  · simpa only [←compl_extension,compl_compl] using ar
  · simpa only [←compl_extension] using bb
  · simpa only [←compl_extension,compl_compl] using br
  · intro H h
    exact no Hᶜ ⟨h.2,by simpa using h.1⟩

/-- The number of differing entries in the two neighborhood vectors plus the
two forced clique orders is at most the size of the common old vertex set. -/
theorem ramsey_pair_distance (G : SimpleGraph V) (A B : Finset V) (r b : ℕ)
    (bound : SimpleGraph.classicalRamsey (r+2) (b+2) ≤ Fintype.card V+2)
    (ar : (extension G A).CliqueFree (r+2)) (ab : (extension G A)ᶜ.CliqueFree (b+2))
    (br : (extension G B).CliqueFree (r+2)) (bb : (extension G B)ᶜ.CliqueFree (b+2)) :
    ((A ∩ B) ∪ (Aᶜ ∩ Bᶜ))ᶜ.card+r+b ≤ Fintype.card V := by
  classical
  obtain ⟨⟨S,hs,hS⟩,⟨T,ht,hT⟩⟩:=ramsey_pair_common_cliques G A B r b bound ar ab br bb
  have red:=Finset.card_le_card hS
  have blue:=Finset.card_le_card hT
  rw [hs.card_eq] at red
  rw [ht.card_eq] at blue
  have dis : Disjoint (A ∩ B) (Aᶜ ∩ Bᶜ) := Finset.disjoint_left.mpr (fun _ h₁ h₂ =>
    (Finset.mem_compl.mp (Finset.mem_inter.mp h₂).1) (Finset.mem_inter.mp h₁).1)
  have count:=Finset.card_compl_add_card ((A ∩ B) ∪ (Aᶜ ∩ Bᶜ))
  rw [Finset.card_union_of_disjoint dis] at count
  omega

/-- At maximum one-extension order and with positive residual order in at
least one color, opposite stars cannot both extend the same Ramsey avoider. -/
theorem ramsey_no_opposite_extensions (G : SimpleGraph V) (A : Finset V) (r b : ℕ) (pos : 0<r+b)
    (bound : SimpleGraph.classicalRamsey (r+2) (b+2) ≤ Fintype.card V+2)
    (ar : (extension G A).CliqueFree (r+2)) (ab : (extension G A)ᶜ.CliqueFree (b+2)) :
    ¬ ((extension G Aᶜ).CliqueFree (r+2) ∧ (extension G Aᶜ)ᶜ.CliqueFree (b+2)) := by
  intro h
  have d:=ramsey_pair_distance G A Aᶜ r b bound ar ab h.1 h.2
  simp at d
  omega

end Erdos77Extension

#print axioms Erdos77Extension.joined_pair_witness
#print axioms Erdos77Extension.ramsey_pair_common_cliques
#print axioms Erdos77Extension.ramsey_pair_distance
#print axioms Erdos77Extension.ramsey_no_opposite_extensions
