import FreimanChartEdgeCoding

namespace E138Regularity.Higher
open Finset
open scoped Pointwise
open Classical

/-- A translated Ruzsa cover has a distinguished center zero. Choosing it
whenever possible makes the cyclic code agree with the original difference map. -/
theorem zero_prioritized_difference_cover {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p))
    (hS:S.Nonempty) :
    ∃ (Y:Finset (ZMod p)) (center:Y→ZMod p) (label:ZMod p→Y), Y.card*S.card≤p ∧
      (∀ x,x-center (label x)∈S-S) ∧ (∀ x∈S-S,center (label x)=0) := by
  classical
  have positive : (0:ℝ)<S.card := by exact_mod_cast hS.card_pos
  have small : (((univ:Finset (ZMod p))+S).card:ℝ)≤(p:ℝ)/(S.card:ℝ)*S.card := by
    rw [div_mul_cancel₀ _ positive.ne']
    exact_mod_cast (show ((univ:Finset (ZMod p))+S).card≤p by
      simpa using Finset.card_le_univ ((univ:Finset (ZMod p))+S))
  obtain ⟨Y,_,size,cover⟩:=Finset.ruzsa_covering_add hS small
  have natSize:Y.card*S.card≤p := by exact_mod_cast (le_div_iff₀ positive).mp size
  obtain ⟨z,hz,_,_,_⟩:=Finset.mem_add.mp (cover (mem_univ (0:ZMod p)))
  let zero:Y:=⟨z,hz⟩
  let c (i:Y):ZMod p:=i.val-z
  have c0:c zero=0 := by simp [c,zero]
  have possible (x:ZMod p) : ∃ i:Y,x-c i∈S-S := by
    obtain ⟨a,ha,t,ht,eq⟩:=Finset.mem_add.mp (cover (mem_univ (x+z)))
    refine ⟨⟨a,ha⟩,?_⟩
    have e : x-(a-z)=t := by calc
      _ = (x+z)-a := by abel
      _ = t := by rw [←eq];abel
    simpa only [c,e] using ht
  choose prev hprev using possible
  let label (x:ZMod p) := if x∈S-S then zero else prev x
  refine ⟨Y,c,label,natSize,?_,?_⟩
  · intro x
    by_cases hx:x∈S-S
    · simpa [label,hx,c0] using hx
    · simpa [label,hx] using hprev x
  · intro x hx
    simp [label,hx,c0]

/-- Uniform cardinality bound for the *whole* scalar Freiman-four function
space restricted to one common source set. It applies to any family size. -/
theorem dense_domain_freiman_law_count {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p))
    (hS:S.Nonempty) (maps:Finset (S→ZMod p))
    (extend:∀ u∈maps, ∃ f:ZMod p→ZMod p,
      IsAddFreimanHom 4 (S:Set (ZMod p)) Set.univ f ∧ ∀ x:S,u x=f x) :
    ∃ n:ℕ,n*S.card≤p ∧ maps.card≤p^(n*n+1) := by
  obtain ⟨o,ho⟩:=hS
  obtain ⟨Y,c,label,size,inside,base⟩:=zero_prioritized_difference_cover S ⟨o,ho⟩
  exact ⟨Y.card,size,by simpa using
    card_freiman_chart_laws S o ho c label inside base maps extend⟩

end E138Regularity.Higher