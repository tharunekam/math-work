import lemmas.WeightedSidonCollisionC022
import lemmas.LongMixedTransportC022

/-!
# Exact weighted transport of mixed edges

Session `sess-20261210-0111-c022`. Finite long-transport formalization of
e7c4 section 3 and polarized-9c42 section 4, retaining session3727's endpoint
code and the weighted-incidence definitions. The asymptotic offset and
output-horizon mass problems remain open.
-/

namespace LongMixedWeightC022

open Finset WeightedSidonCollisionC022

abbrev Edge := Pair × RemotePair

/-- A mixed edge retains both low marks, both remote marks, and the remote tag. -/
def mixedEdges (J P : Finset ℕ) (R : ℕ → Finset ℕ) (K : ℕ) : Finset Edge :=
  (incPairs P ×ˢ remotePairs J R).filter fun e =>
    0 < Nat.dist (e.1.2 - e.1.1) (gap e.2) ∧
      Nat.dist (e.1.2 - e.1.1) (gap e.2) ≤ K

/-- Sort the two long cross-gap labels of an actual tagged edge. -/
def edgeTransport (e : Edge) : Pair :=
  LongMixedTransportC022.transport e.1.1 e.1.2 e.2.2.1 e.2.2.2

/-- The finite family of transported long-label pairs, with duplicates removed. -/
def longPairs (J P : Finset ℕ) (R : ℕ → Finset ℕ) (K : ℕ) : Finset Pair :=
  (mixedEdges J P R K).image edgeTransport

/-- The concrete edge membership facts include every endpoint and block tag. -/
theorem mem_mixedEdges {J P : Finset ℕ} {R : ℕ → Finset ℕ} {K j a c z t : ℕ} :
    ((a,c), (⟨j,(z,t)⟩ : RemotePair)) ∈ mixedEdges J P R K ↔
      a ∈ P ∧ c ∈ P ∧ a < c ∧ j ∈ J ∧ z ∈ R j ∧ t ∈ R j ∧ z < t ∧
        0 < Nat.dist (c-a) (t-z) ∧ Nat.dist (c-a) (t-z) ≤ K := by
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hprod, hclose⟩
    rcases Finset.mem_product.mp hprod with ⟨hlow, hremote⟩
    rcases Finset.mem_filter.mp hlow with ⟨hlowprod, hac⟩
    rcases Finset.mem_product.mp hlowprod with ⟨ha, hc⟩
    rcases Finset.mem_sigma.mp hremote with ⟨hj, hpair⟩
    rcases Finset.mem_filter.mp hpair with ⟨hremoteprod, hzt⟩
    rcases Finset.mem_product.mp hremoteprod with ⟨hz, ht⟩
    exact ⟨ha, hc, hac, hj, hz, ht, hzt, hclose.1, hclose.2⟩
  · rintro ⟨ha, hc, hac, hj, hz, ht, hzt, hpos, hbound⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hc⟩, hac⟩,
        Finset.mem_sigma.mpr ⟨hj,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz,ht⟩, hzt⟩⟩⟩,
      ⟨hpos, hbound⟩⟩

/-- The exact mixed weight is the low product weight summed over actual edges. -/
theorem mixedWeight_eq_edges {J P : Finset ℕ} {R : ℕ → Finset ℕ}
    (w : ℕ → ℕ) (K : ℕ)
    (hinj : Set.InjOn gap (remotePairs J R : Set RemotePair)) :
    mixedWeight J P R w K = ∑ e ∈ mixedEdges J P R K, pairWeight w e.1 := by
  rw [mixedWeight_eq_tagged_pairs w K hinj]
  simp only [mixedEdges, WeightedMixedDegreeC022.neighborIndices,
    sum_filter, sum_product]

/-- Actual marked endpoints and unique remote gap labels make the transport
injective even when the input retains its remote block tag. -/
theorem edgeTransport_injOn {b : ℕ → ℕ} (code : EndpointGapInvolution.Consistent b)
    {J P : Finset ℕ} {R : ℕ → Finset ℕ} {K : ℕ}
    (hP : ∀ a ∈ P, EndpointGapInvolution.Mark b a)
    (hR : ∀ j ∈ J, ∀ z ∈ R j, EndpointGapInvolution.Mark b z)
    (hsep : ∀ a ∈ P, ∀ j ∈ J, ∀ z ∈ R j, a < z)
    (hinj : Set.InjOn gap (remotePairs J R : Set RemotePair)) :
    Set.InjOn edgeTransport (mixedEdges J P R K : Set Edge) := by
  rintro ⟨⟨a,c⟩,⟨j,⟨z,t⟩⟩⟩ hx ⟨⟨a',c'⟩,⟨j',⟨z',t'⟩⟩⟩ hy heq
  rcases mem_mixedEdges.mp hx with ⟨ha,hc,hac,hj,hz,ht,hzt,_,_⟩
  rcases mem_mixedEdges.mp hy with ⟨ha',hc',hac',hj',hz',ht',hzt',_,_⟩
  have hquad := LongMixedTransportC022.transport_injective code
    (hP a ha) (hP c hc) (hR j hj z hz) (hR j hj t ht)
    (hP a' ha') (hP c' hc') (hR j' hj' z' hz') (hR j' hj' t' ht')
    hac (hsep c hc j hj z hz) hzt hac' (hsep c' hc' j' hj' z' hz') hzt' heq
  rcases hquad with ⟨rfl,rfl,rfl,rfl⟩
  have hr : (⟨j,(z,t)⟩ : RemotePair) ∈ remotePairs J R :=
    Finset.mem_sigma.mpr ⟨hj,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz,ht⟩,hzt⟩⟩
  have hr' : (⟨j',(z,t)⟩ : RemotePair) ∈ remotePairs J R :=
    Finset.mem_sigma.mpr ⟨hj',
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz',ht'⟩,hzt'⟩⟩
  have htag := hinj hr hr' rfl
  exact Prod.ext rfl htag

/-- The image sum keeps every mixed-edge product weight exactly. -/
theorem mixedWeight_eq_longPairs {b : ℕ → ℕ} (code : EndpointGapInvolution.Consistent b)
    {J P : Finset ℕ} {R : ℕ → Finset ℕ} (w : ℕ → ℕ) (K : ℕ)
    (hP : ∀ a ∈ P, EndpointGapInvolution.Mark b a)
    (hR : ∀ j ∈ J, ∀ z ∈ R j, EndpointGapInvolution.Mark b z)
    (hsep : ∀ a ∈ P, ∀ j ∈ J, ∀ z ∈ R j, a < z)
    (hinj : Set.InjOn gap (remotePairs J R : Set RemotePair)) :
    mixedWeight J P R w K =
      ∑ q ∈ longPairs J P R K, pairWeight (fun d => w (b d)) q := by
  rw [mixedWeight_eq_edges w K hinj, longPairs,
    Finset.sum_image (edgeTransport_injOn code hP hR hsep hinj)]
  apply Finset.sum_congr rfl
  rintro ⟨⟨a,c⟩,⟨j,⟨z,t⟩⟩⟩ he
  rcases mem_mixedEdges.mp he with ⟨ha,hc,hac,hj,hz,ht,hzt,_,_⟩
  exact (LongMixedTransportC022.transport_weight code w
    (hP a ha) (hP c hc) (hR j hj z hz) (hR j hj t ht)
    hac (hsep c hc j hj z hz) hzt).symm

/-- The concrete Sidon-block version derives all label uniqueness from the
original consistency and disjointness hypotheses. -/
theorem marked_mixedWeight_eq_longPairs {b : ℕ → ℕ}
    (code : EndpointGapInvolution.Consistent b)
    (J P : Finset ℕ) (R : ℕ → Finset ℕ) (w : ℕ → ℕ) (K : ℕ)
    (hP : ∀ a ∈ P, EndpointGapInvolution.Mark b a)
    (hR : ∀ j ∈ J, ∀ z ∈ R j, EndpointGapInvolution.Mark b z)
    (hsep : ∀ a ∈ P, ∀ j ∈ J, ∀ z ∈ R j, a < z)
    (hdisjoint : ∀ j ∈ J, ∀ k ∈ J, ∀ z ∈ R j, z ∈ R k → j = k) :
    mixedWeight J P R w K =
      ∑ q ∈ longPairs J P R K, pairWeight (fun d => w (b d)) q := by
  apply mixedWeight_eq_longPairs code w K hP hR hsep
  change Set.InjOn (fun p : RemotePair => p.2.2 - p.2.1) _
  exact WeightedSidonBridgeC022.tagged_remote_gap_injOn code J R hR hdisjoint

/-- Every output consists of positive represented labels, in increasing order,
whose positive distance is at most the original mixed-edge radius. -/
theorem mem_longPairs_spec {b : ℕ → ℕ} (code : EndpointGapInvolution.Consistent b)
    {J P : Finset ℕ} {R : ℕ → Finset ℕ} {K : ℕ}
    (hP : ∀ a ∈ P, EndpointGapInvolution.Mark b a)
    (hR : ∀ j ∈ J, ∀ z ∈ R j, EndpointGapInvolution.Mark b z)
    (hsep : ∀ a ∈ P, ∀ j ∈ J, ∀ z ∈ R j, a < z)
    {q : Pair} (hq : q ∈ longPairs J P R K) :
    0 < q.1 ∧ q.1 < q.2 ∧ 0 < b q.1 ∧ 0 < b q.2 ∧
      0 < Nat.dist q.1 q.2 ∧ Nat.dist q.1 q.2 ≤ K := by
  rcases Finset.mem_image.mp hq with ⟨⟨⟨a,c⟩,⟨j,⟨z,t⟩⟩⟩,he,rfl⟩
  rcases mem_mixedEdges.mp he with ⟨ha,hc,hac,hj,hz,ht,hzt,hpos,hbound⟩
  have hcz := hsep c hc j hj z hz
  have hp := LongMixedTransportC022.transport_pos hac hcz hzt
  have hlt := LongMixedTransportC022.transport_lt code
    (hP a ha) (hP c hc) (hR j hj z hz) (hR j hj t ht) hac hcz hzt
  have hr := LongMixedTransportC022.transport_represented code
    (hP a ha) (hP c hc) (hR j hj z hz) (hR j hj t ht) hac hcz hzt
  have hd : Nat.dist (edgeTransport ((a,c),⟨j,(z,t)⟩)).1
      (edgeTransport ((a,c),⟨j,(z,t)⟩)).2 = Nat.dist (c-a) (t-z) :=
    LongMixedTransportC022.transport_dist hac hcz hzt
  exact ⟨hp.1,hlt,hr.1,hr.2,by rw [hd]; exact hpos,by rw [hd]; exact hbound⟩

/-- Physical location is preserved in the exact finite form `(B-H,C]`. -/
theorem mem_longPairs_bounds {J P : Finset ℕ} {R : ℕ → Finset ℕ}
    {K H B C : ℕ} (hPbound : ∀ a ∈ P, a ≤ H)
    (hRbound : ∀ j ∈ J, ∀ z ∈ R j, B < z ∧ z ≤ C) (hHB : H ≤ B)
    {q : Pair} (hq : q ∈ longPairs J P R K) :
    B-H < q.1 ∧ q.1 ≤ C ∧ B-H < q.2 ∧ q.2 ≤ C := by
  rcases Finset.mem_image.mp hq with ⟨⟨⟨a,c⟩,⟨j,⟨z,t⟩⟩⟩,he,rfl⟩
  rcases mem_mixedEdges.mp he with ⟨ha,hc,_,hj,hz,ht,_,_,_⟩
  exact LongMixedTransportC022.transport_bounds (hPbound a ha) (hPbound c hc)
    (hRbound j hj z hz).1 (hRbound j hj z hz).2
    (hRbound j hj t ht).1 (hRbound j hj t ht).2 hHB

/-- Both output labels still have their original low-prefix lower endpoints. -/
theorem mem_longPairs_lower_bounds {b : ℕ → ℕ}
    (code : EndpointGapInvolution.Consistent b)
    {J P : Finset ℕ} {R : ℕ → Finset ℕ} {K H : ℕ}
    (hP : ∀ a ∈ P, EndpointGapInvolution.Mark b a)
    (hR : ∀ j ∈ J, ∀ z ∈ R j, EndpointGapInvolution.Mark b z)
    (hsep : ∀ a ∈ P, ∀ j ∈ J, ∀ z ∈ R j, a < z)
    (hPbound : ∀ a ∈ P, a ≤ H)
    {q : Pair} (hq : q ∈ longPairs J P R K) : b q.1 ≤ H ∧ b q.2 ≤ H := by
  rcases Finset.mem_image.mp hq with ⟨⟨⟨a,c⟩,⟨j,⟨z,t⟩⟩⟩,he,rfl⟩
  rcases mem_mixedEdges.mp he with ⟨ha,hc,hac,hj,hz,ht,hzt,_,_⟩
  exact LongMixedTransportC022.transport_lower_bounds code
    (hP a ha) (hP c hc) (hR j hj z hz) (hR j hj t ht)
    hac (hsep c hc j hj z hz) hzt (hPbound a ha) (hPbound c hc)

end LongMixedWeightC022

#print axioms LongMixedWeightC022.mem_mixedEdges
#print axioms LongMixedWeightC022.mixedWeight_eq_edges
#print axioms LongMixedWeightC022.edgeTransport_injOn
#print axioms LongMixedWeightC022.mixedWeight_eq_longPairs
#print axioms LongMixedWeightC022.marked_mixedWeight_eq_longPairs
#print axioms LongMixedWeightC022.mem_longPairs_spec
#print axioms LongMixedWeightC022.mem_longPairs_bounds
#print axioms LongMixedWeightC022.mem_longPairs_lower_bounds
