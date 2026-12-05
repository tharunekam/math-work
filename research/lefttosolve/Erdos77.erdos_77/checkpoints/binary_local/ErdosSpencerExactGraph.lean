/-
The construction of the color-support graph and extraction of the graph on
Fin n adapt Juan Pablo Traverso Gianini's LocalLemmaLib/LocalLemma.lean,
Copyright (c) 2026 Juan Pablo Traverso Gianini, Apache License 2.0,
jtraverso/lovasz-local-lemma@9d020fa8fb20e9426c2d6780a3cfab4a68794d89.
The finite Ramsey criterion formalizes Igal Sason (2026), Theorem 4.5,
DOI 10.3934/math.2026798.
-/
import LocalLemmaLib.LocalLemma
import ErdosSpencerExactCount
import RamseyBounds

namespace Erdos77SpencerExact

theorem closed_pos {n k : ℕ} (hk : 2≤k) (hn : k≤n) : 0<closed n k :=by
  classical
  have hc : k≤(Finset.univ : Finset (Fin n)).card:=by simpa using hn
  obtain ⟨S,hs,cs⟩:=Finset.exists_subset_card_eq hc
  rw [←closed_count S cs hk,Finset.card_pos]
  exact ⟨S,Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hs,cs⟩,by simpa [cs] using hk⟩⟩

/-- Symmetric local-lemma criterion with its exact dependency degree.
The closed-neighborhood size includes the event itself. -/
theorem exists_exact {n k : ℕ} (hk : 2≤k) (hn : k≤n)
    (h : 2*Real.exp 1*(closed n k:ℝ)≤2^(k.choose 2)) :
    ∃ G : SimpleGraph (Fin n),G.CliqueFree k∧Gᶜ.CliqueFree k :=by
  classical
  set P := (Finset.univ : Finset (Fin n)).powersetCard k with hP
  set f : Fin P.card ≃ P := P.equivFin.symm with hf
  let D : Fin P.card → Finset (Finset (Fin n)) := fun a => (f a).1.powersetCard 2
  let Γ : SimpleGraph (Fin P.card) :=
    SimpleGraph.fromRel fun a b => 2 ≤ ((f a).1 ∩ (f b).1).card
  have hfk : ∀ a, (f a).1.card = k := fun a => (Finset.mem_powersetCard.1 (f a).2).2
  have hΓ : ∀ i j, j ≠ i → ¬ Γ.Adj i j → Disjoint (D i) (D j) := by
    intro i j hji hadj
    have hlt : ¬ 2 ≤ ((f i).1 ∩ (f j).1).card := by
      intro hc
      exact hadj ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hji.symm, Or.inl hc⟩)
    rw [Finset.disjoint_left]
    intro e hei hej
    rw [Finset.mem_powersetCard] at hei hej
    apply hlt
    rw [← hei.2]
    exact Finset.card_le_card (Finset.subset_inter hei.1 hej.1)
  have hD : ∀ a, k.choose 2 ≤ (D a).card := by
    intro a
    simp only [D, Finset.card_powersetCard, hfk]; rfl
  have hdeg : ∀ a, Γ.degree a ≤ closed n k-1 :=by
    intro a
    let S:=(f a).1
    let X:=(Γ.neighborFinset a).image (fun b=>(f b).1)
    have he : X.card=Γ.degree a :=by
      rw [←SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_image_of_injective _ (fun b b' eq=>f.injective (Subtype.ext eq))
    have hne : S∉X :=by
      intro hs
      obtain ⟨b,hb,hba⟩:=Finset.mem_image.1 hs
      have eq : b=a:=f.injective (Subtype.ext hba)
      subst b
      exact Γ.irrefl (SimpleGraph.mem_neighborFinset.1 hb)
    have sub : insert S X⊆P.filter (fun T=>2≤(T∩S).card) :=by
      intro T ht
      rcases Finset.mem_insert.1 ht with rfl|hx
      · exact Finset.mem_filter.2 ⟨(f a).2,by simpa [S,hfk] using hk⟩
      · obtain ⟨b,hb,rfl⟩:=Finset.mem_image.1 hx
        rw [SimpleGraph.mem_neighborFinset,SimpleGraph.fromRel_adj] at hb
        apply Finset.mem_filter.2
        refine ⟨(f b).2,?_⟩
        rcases hb.2 with h'|h'
        · rw [Finset.inter_comm]
          exact h'
        · exact h'
    have bound:=Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem hne,he] at bound
    have eq : (P.filter (fun T=>2≤(T∩S).card)).card=closed n k :=
      closed_count S (hfk a) hk
    omega
  have dc : ((closed n k-1:ℕ):ℝ)+1=(closed n k:ℝ) :=by
    exact_mod_cast Nat.sub_add_cancel (closed_pos hk hn)
  have hc : Real.exp 1*(2*(1/2)^(k.choose 2))*(((closed n k-1:ℕ):ℝ)+1)≤1 :=by
    rw [dc,one_div_pow,mul_one_div,mul_div_assoc',div_mul_eq_mul_div,div_le_one (by positivity)]
    linarith
  obtain ⟨ω,hω⟩:=LocalLemma.exists_good_coloring D Γ hΓ hD hdeg hc
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v => ω {u, v} = true
  have key : ∀ S : Finset (Fin n), S.card = k → ∀ b : Bool,
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ω {u, v} = b) → False := by
    intro S hS b hb
    have hSP : S ∈ P := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩
    apply hω (f.symm ⟨S, hSP⟩)
    refine ⟨b, fun e he => ?_⟩
    simp only [D, Equiv.apply_symm_apply, Finset.mem_powersetCard] at he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he.2
    exact hb u (he.1 (by simp)) v (he.1 (by simp)) huv
  refine ⟨G, fun S hS => ?_, fun S hS => ?_⟩
  · refine key S hS.card_eq true fun u hu v hv huv => ?_
    have := ((SimpleGraph.fromRel_adj _ _ _).1 (hS.isClique hu hv huv)).2
    rcases this with h' | h'
    · exact h'
    · rwa [Finset.pair_comm]
  · refine key S hS.card_eq false fun u hu v hv huv => ?_
    have := hS.isClique hu hv huv
    rw [SimpleGraph.compl_adj, SimpleGraph.fromRel_adj] at this
    have h' : ¬ ω {u, v} = true := fun h' => this.2 ⟨huv, Or.inl h'⟩
    simpa using h'

theorem canonical {n k : ℕ} (hk : 2≤k) (hn : k≤n)
    (h : 2*Real.exp 1*(closed n k:ℝ)≤2^(k.choose 2)) : n<SimpleGraph.diagonalRamsey k :=by
  obtain ⟨G,red,blue⟩:=exists_exact hk hn h
  by_contra! no
  exact (Erdos77Bounds.diagonalRamsey_property_of_card k (by simpa using no) G) ⟨red,blue⟩

theorem canonical_integer {n k : ℕ} (hk : 2≤k) (hn : k≤n)
    (h : 6*closed n k≤2^(k.choose 2)) : n<SimpleGraph.diagonalRamsey k :=by
  apply canonical hk hn
  calc
    _ ≤ 6*(closed n k:ℝ) :=mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (by positivity)
    _ ≤ _ :=by exact_mod_cast h

end Erdos77SpencerExact

#print axioms Erdos77SpencerExact.closed_pos
#print axioms Erdos77SpencerExact.exists_exact
#print axioms Erdos77SpencerExact.canonical
#print axioms Erdos77SpencerExact.canonical_integer
