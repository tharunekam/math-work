import W34HallFibers
import W34GraphMoments

/-!
# Recovering an actual graph from uniform singleton fibers
-/

namespace W34HallGraph

open W34GroupSigned W34HallFibers W34GraphMoments

variable {B C : Type*} [DecidableEq B] [DecidableEq C] [Fintype B]

omit [DecidableEq C] [Fintype B] in
theorem existsUnique_over_fst (A : Finset (B × C))
    (h : ∀ b, (A.filter (fun p => p.1=b)).card=1) (b : B) :
    ∃! c : C, (b,c) ∈ A := by
  obtain ⟨⟨u,v⟩,huv⟩ := Finset.card_eq_one.mp (h b)
  have hm : (u,v) ∈ A.filter (fun p => p.1=b) := by rw [huv]; exact Finset.mem_singleton_self _
  obtain ⟨hA,hu⟩ := Finset.mem_filter.mp hm
  change u=b at hu
  subst u
  refine ⟨v,hA,?_⟩
  intro c hc
  have hh : (b,c) ∈ A.filter (fun p => p.1=b) := Finset.mem_filter.mpr ⟨hc,rfl⟩
  rw [huv] at hh
  exact congrArg Prod.snd (Finset.mem_singleton.mp hh)

theorem exists_graph_of_singleton_fibers (A : Finset (B × C))
    (h : ∀ b, (A.filter (fun p => p.1=b)).card=1) :
    ∃ f : B → C, A = labels f := by
  classical
  choose f hf using fun b => (existsUnique_over_fst A h b).exists
  refine ⟨f, ?_⟩
  ext p
  obtain ⟨b,c⟩ := p
  constructor
  · intro hc
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, Prod.ext rfl
      ((existsUnique_over_fst A h b).unique (hf b) hc)⟩
  · intro hp
    obtain ⟨d,_,he⟩ := Finset.mem_image.mp hp
    exact he ▸ hf d

theorem exists_graph_of_perfect [AddCommGroup B] [AddCommGroup C] [Fintype C]
    {A : Finset (B × C)} (hB3 : IsB3 A) (hS : signedSupport A=Finset.univ)
    (hodd : ¬ 2 ∣ Fintype.card B) (hm : Fintype.card B = A.card) :
    ∃ f : B → C, A = labels f := by
  apply exists_graph_of_singleton_fibers
  intro b
  exact hall_fiber_card_one hB3 hS (AddMonoidHom.fst B C)
    (fun z => ⟨(z,0),rfl⟩) hodd hm b

end W34HallGraph
