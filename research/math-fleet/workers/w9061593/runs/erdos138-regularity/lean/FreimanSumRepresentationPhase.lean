import Mathlib
namespace E138Regularity.Higher
open Finset
open scoped BigOperators
open Classical

noncomputable def scalarSumRepresentations {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S:Finset G) (m:ℕ) (t:G) : Finset (Fin m→G) :=
  univ.filter fun v=>(∀ i,v i∈S) ∧ (∑ i,v i)=t

/-- Every ordered m-sum of prescribed inputs has a unique *output sum* on
the full representation fiber, including its representation multiplicity. -/
theorem freiman_one_output_per_sum {G H:Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq G] (S:Finset G) (m:ℕ) (f:G→H)
    (law:IsAddFreimanHom m (S:Set G) Set.univ f) :
    ∃ value:G→H,∀ (t:G) (a:Fin m→G),a∈scalarSumRepresentations S m t →
      ∑ i,f (a i)=value t := by
  classical
  let ms (a:Fin m→G):Multiset G:=(univ:Finset (Fin m)).val.map a
  have supported (t:G) (a:Fin m→G) (ha:a∈scalarSumRepresentations S m t) :
      ∀ ⦃x⦄,x∈ms a→x∈S := by
    intro x hx
    obtain ⟨i,_,rfl⟩:=Multiset.mem_map.mp hx
    exact (Finset.mem_filter.mp ha).2.1 i
  have card (a:Fin m→G):(ms a).card=m := by simp [ms]
  have sum (a:Fin m→G):(ms a).sum=∑ i,a i := rfl
  have output (a:Fin m→G):((ms a).map f).sum=∑ i,f (a i) := by
    unfold ms
    rw [Multiset.map_map]
    rfl
  let val (t:G) := if ht:(scalarSumRepresentations S m t).Nonempty then
    ∑ i,f (Classical.choose ht i) else 0
  refine ⟨val,?_⟩
  intro t a ha
  have h:(scalarSumRepresentations S m t).Nonempty:=⟨a,ha⟩
  have hv:Classical.choose h∈scalarSumRepresentations S m t := Classical.choose_spec h
  rw [val,dif_pos h]
  rw [←output,←output]
  apply law.map_sum_eq_map_sum (supported t a ha) (supported t _ hv) (card _) (card _)
  rw [sum,sum,(Finset.mem_filter.mp ha).2.2,(Finset.mem_filter.mp hv).2.2]

/-- All character modulations factor out of every m-fold convolution fiber.
Taking squared norms therefore recovers exactly the unmodulated energy. -/
theorem freiman_sum_modulation_factor {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p)) (m:ℕ)
    (f:ZMod p→ZMod p) (law:IsAddFreimanHom m (S:Set (ZMod p)) Set.univ f) :
    ∃ value:ZMod p→ZMod p,∀ (u:AddChar (ZMod p) ℂ) (t:ZMod p),
      (∑ a∈scalarSumRepresentations S m t,u (∑ i,f (a i)))=
        ((scalarSumRepresentations S m t).card:ℂ)*u (value t) := by
  obtain ⟨value,spec⟩:=freiman_one_output_per_sum S m f law
  refine ⟨value,?_⟩
  intro u t
  calc
    _ = ∑ _a∈scalarSumRepresentations S m t,u (value t) := by
      exact Finset.sum_congr rfl (fun a ha=>congrArg u (spec t a ha))
    _ = _ := by simp [nsmul_eq_mul]

end E138Regularity.Higher