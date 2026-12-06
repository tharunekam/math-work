import RamseyRowBallSample

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Shattering on sampled coordinates forces those coordinates to be
distinct. All their subsets are then realized by actual neighborhoods. -/
theorem shatters_image_of_sample (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {q : ℕ} (t : Fin q → V) {T : Finset (Fin q)}
    (sh : (S.image (traceAt G t)).Shatters T) :
    Set.InjOn t (T : Set (Fin q)) ∧
      (S.image (fun v => (G.neighborFinset v : Finset _))).Shatters (T.image t) := by
  classical
  constructor
  · intro i hi j hj eqn
    obtain ⟨f,hf,cut⟩:=sh (Finset.singleton_subset_iff.mpr hi)
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hf
    have pi : i∈T∩traceAt G t u := by rw [cut];exact Finset.mem_singleton_self i
    have hit : G.Adj u (t i):=(mem_traceAt G t u i).mp (Finset.mem_inter.mp pi).2
    have pj : j∈T∩traceAt G t u :=
      Finset.mem_inter.mpr ⟨hj,(mem_traceAt G t u j).mpr (eqn ▸ hit)⟩
    rw [cut] at pj
    exact (Finset.mem_singleton.mp pj).symm
  · intro P hp
    let U:=T.filter (fun i => t i∈P)
    obtain ⟨f,hf,cut⟩:=sh (show U⊆T from Finset.filter_subset _ _)
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hf
    refine ⟨G.neighborFinset u,Finset.mem_image.mpr ⟨u,hu,rfl⟩,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨im,edge⟩:=Finset.mem_inter.mp hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp im
      have p : i∈T∩traceAt G t u := Finset.mem_inter.mpr
        ⟨hi,(mem_traceAt G t u i).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp edge)⟩
      rw [cut] at p
      exact (Finset.mem_filter.mp p).2
    · intro hx
      have im:=hp hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp im
      have hU : i∈U:=Finset.mem_filter.mpr ⟨hi,hx⟩
      rw [←cut] at hU
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i,hi,rfl⟩,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((mem_traceAt G t u i).mp (Finset.mem_inter.mp hU).2)⟩

/-- Projecting onto any coordinate sequence can only reduce neighborhood
VC dimension, even if the same coordinate appears several times. -/
theorem trace_vcDim_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {q : ℕ} (t : Fin q → V) :
    (S.image (traceAt G t)).vcDim≤(S.image (fun v => (G.neighborFinset v : Finset _))).vcDim := by
  change (S.image (traceAt G t)).shatterer.sup Finset.card≤_
  apply Finset.sup_le
  intro T hT
  obtain ⟨inj,sh⟩:=shatters_image_of_sample G S t (Finset.mem_shatterer.mp hT)
  rw [←Finset.card_image_of_injOn inj]
  exact sh.card_le_vcDim

/-- Finite obstruction for the ordinary graph neighborhood VC dimension:
the sum of the first binomial coefficients at cutoff d bounds every
separated family if its ambient neighborhood VC dimension is at most d. -/
theorem separated_card_le_sauer (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (D q d : ℕ)
    (separated : ∀u∈S,∀v∈S,u≠v → D≤externalDistance G u v)
    (room : S.card^2*(Fintype.card V-D)^q<(Fintype.card V)^q)
    (low : (S.image (fun v => (G.neighborFinset v : Finset _))).vcDim≤d) :
    S.card≤∑j∈Finset.Iic d,q.choose j := by
  obtain ⟨t,actual⟩:=separated_trace_growth G S D q separated room
  apply actual.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact Finset.mem_Iic.mpr (((Finset.mem_Iic.mp hj).trans (trace_vcDim_le G S t)).trans low)
  · exact fun _ _ _ => Nat.zero_le _

end Erdos77RowBalls

#print axioms Erdos77RowBalls.shatters_image_of_sample
#print axioms Erdos77RowBalls.trace_vcDim_le
#print axioms Erdos77RowBalls.separated_card_le_sauer
