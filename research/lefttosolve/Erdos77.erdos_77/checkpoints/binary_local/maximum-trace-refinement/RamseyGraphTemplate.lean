import RamseyBipartiteBudget
import RamseyQuartetBudget
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos77Template

open Finset SimpleGraph

private theorem weight_comap {V W : Type*} (G : SimpleGraph W) (e : V → W)
    (inj : Function.Injective e) (a : W → ℕ) (A : ℕ) (h : WeightCap G a A) :
    WeightCap (G.comap e) (fun i => a (e i)) A := by
  classical
  intro C clique
  have imageClique : G.IsClique ((C.image e : Finset W) : Set W) := by
    intro v hv w hw neq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    exact clique hi hj (fun eq => neq (congrArg e eq))
  have cap := h (C.image e) imageClique
  rw [Finset.sum_image (fun _ _ _ _ eq => inj eq)] at cap
  exact cap

private theorem compl_comap_injective {V W : Type*} (G : SimpleGraph W) (e : V → W)
    (inj : Function.Injective e) : (G.comap e)ᶜ = Gᶜ.comap e := by
  ext i j
  change (i≠j ∧ ¬ G.Adj (e i) (e j)) ↔ (e i≠e j ∧ ¬ G.Adj (e i) (e j))
  constructor
  · exact fun h => ⟨fun eq => h.1 (inj eq),h.2⟩
  · exact fun h => ⟨fun eq => h.1 (congrArg e eq),h.2⟩

/-- Restrict both true clique budgets to any four distinct vertices. -/
theorem four_area_of_distinct {V : Type*} (G : SimpleGraph V)
    (a b : V → ℕ) (A B : ℕ) (red : WeightCap G a A) (blue : WeightCap Gᶜ b B)
    (i j k l : V) (hij : i≠j) (hik : i≠k) (hil : i≠l)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) :
    a i*b i+a j*b j+a k*b k+a l*b l ≤ A*B := by
  classical
  let e : Fin 4 → V := ![i,j,k,l]
  have inj : Function.Injective e := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp_all [e,ne_comm]
  have red' := weight_comap G e inj a A red
  have blue' := weight_comap Gᶜ e inj b B blue
  rw [← compl_comap_injective G e inj] at blue'
  have bound := four_vertex_area (G.comap e) (fun v => a (e v)) (fun v => b (e v))
    A B red' blue'
  simpa [Fin.sum_univ_four,e] using bound

/-- A true graph template on between four and 4^p vertices has the
weighted area-power budget for any positive integer p. -/
theorem graph_template_power {V : Type*} [Fintype V] (G : SimpleGraph V)
    (a b : V → ℕ) (A B p : ℕ) (hp : 0<p)
    (small : 4≤Fintype.card V) (large : Fintype.card V≤4^p)
    (red : WeightCap G a A) (blue : WeightCap Gᶜ b B) :
    (∑ i,(a i*b i)^p)≤(A*B)^p := by
  classical
  apply Erdos77PascalModel.quartet_power_budget univ (fun i => a i*b i) p (A*B) hp
    (by simpa using small) (by simpa using large)
  intro i _ j _ k _ l _ hij hik hil hjk hjl hkl
  exact four_area_of_distinct G a b A B red blue i j k l hij hik hil hjk hjl hkl

end Erdos77Template

#print axioms Erdos77Template.four_area_of_distinct
#print axioms Erdos77Template.graph_template_power
