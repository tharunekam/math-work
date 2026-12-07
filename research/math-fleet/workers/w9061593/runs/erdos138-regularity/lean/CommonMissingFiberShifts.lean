import PrimeDenseQuadAffine

namespace E138Regularity.Higher
open Finset
open scoped BigOperators
open Classical

/-- Fixed missing choices can be picked on an arbitrary finite set of contexts.
No independence between contexts is assumed. -/
theorem exists_common_fiber_choice {A U:Type*} [DecidableEq A] [DecidableEq U]
    (T:Finset A) (C:Finset U) (hc:C.Nonempty) (M:A→Finset U)
    (sub:∀ t∈T,M t⊆C) (third:∀ t∈T,C.card≤3*(M t).card) :
    ∃ u∈C, T.card≤3*(T.filter (fun t=>u∈M t)).card := by
  classical
  have rows (u:U) : (T.filter (fun t=>u∈M t)).card=
      ∑ t∈T, if u∈M t then 1 else 0 := by simp [Finset.sum_boole]
  have col (t:A) (ht:t∈T) :
      (∑ u∈C, if u∈M t then (1:ℕ) else 0)=(M t).card := by
    rw [Finset.sum_boole]
    congr 1
    ext u
    exact ⟨(fun h=>(Finset.mem_filter.mp h).2),fun h=>Finset.mem_filter.mpr ⟨sub t ht h,h⟩⟩
  have mass : (∑ u∈C,(T.filter (fun t=>u∈M t)).card)=∑ t∈T,(M t).card := by
    simp_rw [rows]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl col
  have lb : T.card*C.card ≤ 3*∑ u∈C,(T.filter (fun t=>u∈M t)).card := by
    calc
      _ = ∑ _t∈T,C.card := by simp [nsmul_eq_mul]
      _ ≤ ∑ t∈T,3*(M t).card := Finset.sum_le_sum third
      _ = _ := by rw [←Finset.mul_sum,mass]
  by_contra! small
  have lt := Finset.sum_lt_sum_of_nonempty hc (fun u hu=>small u hu)
  rw [←Finset.mul_sum] at lt
  simp only [Finset.sum_const,nsmul_eq_mul] at lt
  exact (Nat.not_lt_of_ge (by simpa [Nat.mul_comm] using lb)) lt

theorem paired_common_fiber_choices {A U V:Type*}
    [DecidableEq A] [DecidableEq U] [DecidableEq V]
    (T:Finset A) (C:Finset U) (D:Finset V) (hc:C.Nonempty) (hd:D.Nonempty)
    (M:A→Finset U) (N:A→Finset V)
    (hM:∀ t∈T,M t⊆C) (hN:∀ t∈T,N t⊆D)
    (thirdM:∀ t∈T,C.card≤3*(M t).card) (thirdN:∀ t∈T,D.card≤3*(N t).card) :
    ∃ u∈C, ∃ v∈D, T.card≤9*(T.filter (fun t=>u∈M t ∧ v∈N t)).card := by
  classical
  obtain ⟨u,hu,one⟩ := exists_common_fiber_choice T C hc M hM thirdM
  let T' := T.filter (fun t=>u∈M t)
  have sub:T'⊆T := Finset.filter_subset _ _
  obtain ⟨v,hv,two⟩ := exists_common_fiber_choice T' D hd N
    (fun t ht => hN t (sub ht)) (fun t ht=>thirdN t (sub ht))
  have eq : T'.filter (fun t=>v∈N t)=T.filter (fun t=>u∈M t ∧ v∈N t) := by
    ext t
    simp [T',and_assoc]
  rw [eq] at two
  change T.card≤3*T'.card at one
  exact ⟨u,hu,v,hv,by omega⟩

private theorem negs_card {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p)) (hS:S.Nonempty)
    (f:ZMod p→ZMod p) (law:IsAddFreimanHom 6 (S:Set (ZMod p)) Set.univ f)
    (bad:¬ ∃ a b:ZMod p, ∀ x∈S, f x=a*x+b) :
    (univ.erase (0:ZMod p)).card≤3*((quadDomain S)ᶜ).card := by
  classical
  have cut : 3*(quadDomain S).card≤2*p+1 := by
    by_contra! large
    exact bad (scalar_affine_of_large_quad_domain S hS f law large)
  have un : (univ:Finset (ZMod p)).card=p := ZMod.card p
  have bound := Finset.card_le_univ (quadDomain S)
  rw [ZMod.card] at bound
  have ec : ((quadDomain S)ᶜ).card=p-(quadDomain S).card := by rw [Finset.card_compl,ZMod.card]
  rw [ec,Finset.card_erase_of_mem (mem_univ _),un]
  omega

private theorem negs_sub {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p)) (hS:S.Nonempty) :
    (quadDomain S)ᶜ⊆univ.erase 0 := by
  classical
  obtain ⟨o,ho⟩ := hS
  let a : (S:Set (ZMod p)) := ⟨o,ho⟩
  let q : FiberQuad (S:Set (ZMod p)) := ⟨a,a,a,a⟩
  have qz : q.input=0 := by dsimp [q,a,FiberQuad.input]; abel
  have hz : (0:ZMod p)∈quadDomain S := by
    apply Finset.mem_filter.mpr
    exact ⟨mem_univ _,⟨q,qz⟩⟩
  intro u hu
  refine Finset.mem_erase.mpr ⟨?_,mem_univ _⟩
  rintro rfl
  exact (Finset.mem_compl.mp hu) hz

/-- The actual two nonaffine sixth-order frequency fiber families have common,
nonzero, missing quadruple increments on at least one ninth of the original
contexts. This composes the prime Cauchy-Davenport extension with incidence counting. -/
theorem common_missing_in_two_freiman_families {p:ℕ} [Fact p.Prime]
    {A:Type*} [DecidableEq A] (T:Finset A) (SX SY:A→Finset (ZMod p))
    (fx fy:A→ZMod p→ZMod p)
    (nonX:∀ t∈T,(SX t).Nonempty) (nonY:∀ t∈T,(SY t).Nonempty)
    (lawX:∀ t∈T,IsAddFreimanHom 6 (SX t:Set (ZMod p)) Set.univ (fx t))
    (lawY:∀ t∈T,IsAddFreimanHom 6 (SY t:Set (ZMod p)) Set.univ (fy t))
    (badX:∀ t∈T,¬ ∃ a b:ZMod p, ∀ x∈SX t, fx t x=a*x+b)
    (badY:∀ t∈T,¬ ∃ a b:ZMod p, ∀ x∈SY t, fy t x=a*x+b) :
    ∃ u v:ZMod p, u≠0 ∧ v≠0 ∧
      T.card≤9*(T.filter (fun t=>u∉quadDomain (SX t) ∧ v∉quadDomain (SY t))).card := by
  classical
  let C := univ.erase (0:ZMod p)
  have hC : C.Nonempty := ⟨1,Finset.mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  obtain ⟨u,hu,v,hv,h⟩ := paired_common_fiber_choices T C C hC hC
    (fun t=>(quadDomain (SX t))ᶜ) (fun t=>(quadDomain (SY t))ᶜ)
    (fun t ht=>negs_sub _ (nonX t ht)) (fun t ht=>negs_sub _ (nonY t ht))
    (fun t ht=>negs_card _ (nonX t ht) _ (lawX t ht) (badX t ht))
    (fun t ht=>negs_card _ (nonY t ht) _ (lawY t ht) (badY t ht))
  exact ⟨u,v,(Finset.mem_erase.mp hu).1,(Finset.mem_erase.mp hv).1,by simpa using h⟩

end E138Regularity.Higher