import RestrictedCyclicBox

namespace E138Regularity.Higher
open Finset
open scoped BigOperators ComplexConjugate
open Classical

/-- Converting a normalized expectation on a finite subset to an
ambient expectation costs exactly its relative size. -/
theorem expect_subset_measure {G : Type*} [Fintype G] [Nonempty G]
    (D : Finset G) (nonempty : D.Nonempty) (F : G → ℂ) :
    (𝔼 x:G, if x∈D then F x else 0) =
      ((D.card:ℂ)/(Fintype.card G:ℂ))*(𝔼 x:D,F x.val) := by
  classical
  have nz : (D.card:ℂ)≠0 := by exact_mod_cast (Finset.card_pos.mpr nonempty).ne'
  have ambient : (Fintype.card G:ℂ)≠0 := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card G).ne'
  have total : (∑ x:G, if x∈D then F x else 0)=∑ x:D,F x.val := by
    calc
      _ = ∑ x∈D,F x := by simp [← Finset.sum_filter]
      _ = _ := by simp
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,total,Fintype.card_coe]
  field_simp [nz,ambient] <;> ring

noncomputable def permittedEndpointPairs {G : Type*} [Fintype G] (S : Finset G) :
    Finset ((Fin 4 → G)×(Fin 4 → G)) :=
  univ.filter fun e => allEndpointsInside S e.1 e.2

noncomputable def endpointSubtypeEquiv {G : Type*} [Fintype G] (S : Finset G) :
    ((Fin 4 → S)×(Fin 4 → S)) ≃ permittedEndpointPairs S where
  toFun e := ⟨((fun i => (e.1 i).val),(fun i => (e.2 i).val)),
    mem_filter.mpr ⟨mem_univ _,(fun i => (e.1 i).property),fun i => (e.2 i).property⟩⟩
  invFun e := ((fun i => ⟨e.val.1 i,(mem_filter.mp e.property).2.1 i⟩),
    (fun i => ⟨e.val.2 i,(mem_filter.mp e.property).2.2 i⟩))
  left_inv := by rintro ⟨l,r⟩; rfl
  right_inv := by intro e; apply Subtype.ext; rfl

theorem permitted_endpoints_card {G : Type*} [Fintype G] (S : Finset G) :
    (permittedEndpointPairs S).card=S.card^8 := by
  have h := Fintype.card_congr (endpointSubtypeEquiv S)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at h
  rw [←h]
  ring

theorem endpoint_window_measure {G : Type*} [Fintype G] [Nonempty G]
    (S : Finset G) (hit : S.Nonempty) (F : ((Fin 4 → G)×(Fin 4 → G)) → ℂ) :
    (𝔼 e : (Fin 4 → G)×(Fin 4 → G), if allEndpointsInside S e.1 e.2 then F e else 0) =
      ((S.card:ℂ)/(Fintype.card G:ℂ))^8 *
        (𝔼 e : (Fin 4 → S)×(Fin 4 → S), F ((fun i => (e.1 i).val),(fun i => (e.2 i).val))) := by
  classical
  let D := permittedEndpointPairs S
  obtain ⟨z,hz⟩ := hit
  have enough : D.Nonempty := ⟨((fun _ => z),(fun _ => z)),
    mem_filter.mpr ⟨mem_univ _,(fun _ => hz),fun _ => hz⟩⟩
  have mem (e : (Fin 4 → G)×(Fin 4 → G)) : e∈D ↔ allEndpointsInside S e.1 e.2 := by
    simp [D,permittedEndpointPairs]
  have measure := expect_subset_measure D enough F
  have transport : (𝔼 e:D,F e.val)=𝔼 e : (Fin 4 → S)×(Fin 4 → S),
      F ((fun i => (e.1 i).val),(fun i => (e.2 i).val)) :=
    (Fintype.expect_equiv (endpointSubtypeEquiv S) _ _ (fun _ => rfl)).symm
  rw [transport] at measure
  simp only [mem,D,permitted_endpoints_card,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_mul] at measure
  rw [measure,div_pow,show (Fintype.card G:ℂ)^8=(Fintype.card G:ℂ)^4*(Fintype.card G:ℂ)^4 by ring]

end E138Regularity.Higher
