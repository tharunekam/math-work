import RegisteredOriginalBiaffinePairCell

open Finset E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- The extracted physical pair rectangle and the two coordinates of
the registered chart have equivalent index sets. Its complete original
marked set, positive density, and alternative count survive conversion
to the actual registered interface. -/
theorem registered_lifted_planar_pair_marks {p K B J w h : ℕ} [Fact p.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p)
    (base : Fin 2 → ZMod p) (q : ZMod p) (nz : q≠0) (kp : 0<K) (width : B≤K)
    (large : 3*(2*K)≤p) (small : 8*(3*(2*K))*q.val≤p)
    (wl : K≤w) (wh : w≤2*K) (hl : K≤h) (hh : h≤2*K)
    (marks : Finset (Fin w × Fin h)) {δ : ℝ} (nonnegative : 0≤δ)
    (mass : δ*((w*h:ℕ):ℝ)≤marks.card) (jp : 0<J)
    (a b c d : Fin J → ZMod p) (height stride : ZMod p) :
    let site := fun z : Fin w × Fin h =>
      (![base 0+q*(z.1.val:ZMod p),base 1+q*(z.2.val:ZMod p)] : Fin 2 → ZMod p)
    (∀ z ∈ marks, site z ∈ A) →
    (∀ z ∈ marks, ∃ i, ξ (site z)=a i+(z.1.val:ZMod p)*b i+
      (height+stride*(z.2.val:ZMod p))*c i+
      ((z.1.val:ZMod p)*(height+stride*(z.2.val:ZMod p)))*d i) →
    ∃ C : OriginalChartCertificate p 2 B A ξ (δ/(2:ℝ)^2), C.cellCount=1 ∧ C.alternatives=J := by
  classical
  intro site original law
  let len : Fin 2 → ℕ := ![w,h]
  let e := piFinTwoEquiv (fun i => Fin (len i))
  let marked := marks.map e.symm.toEmbedding
  have count : Fintype.card ((i : Fin 2) → Fin (len i))=w*h := by
    calc
      _ = Fintype.card (Fin w × Fin h) := Fintype.card_congr e
      _ = _ := by simp only [Fintype.card_prod,Fintype.card_fin]
  have stayed : δ*(Fintype.card ((i : Fin 2) → Fin (len i)):ℝ)≤marked.card := by
    rw [count,show marked.card=marks.card from card_map _]
    exact mass
  have physical (z : Fin w × Fin h) :
      (fun i => base i+q*(((e.symm z) i).val:ZMod p))=site z := by
    funext i
    exact (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩) i
  apply registered_chart_from_original_biaffine_pair_cells A ξ base q nz kp width large small len
    (Fin.forall_fin_two.mpr ⟨wl,hl⟩) (Fin.forall_fin_two.mpr ⟨wh,hh⟩)
    marked nonnegative stayed jp a b c d height stride
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
    exact (physical t).symm ▸ original t ht
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
    rw [show (fun i => base i+q*((((e.symm.toEmbedding t) i).val):ZMod p))=site t from physical t]
    exact law t ht

end E138Regularity.PhysicalProbeSampling
